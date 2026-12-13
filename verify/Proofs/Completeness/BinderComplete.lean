import Proofs.Completeness.WorkStackB
import Proofs.InferAppBinder.InferBinder

/-!
  `Proofs.Completeness.BinderComplete` — Real-Bytecode `$chk_infer_binder` (`spec_240`,
  `Proofs.InferAppBinder.chkInferBinderInstrs`, 479 bytes) Body Completeness on
  `Generated.All.allKernelEnv` for BOTH `Lam` (`isForall = 0`, `tag = 5`) and
  `ForallE` (`isForall = 1`, `tag = 6`) under `ArenaBudget` + `ArenaMono` + `CompleteState`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.InferAppBinder

/-- Up-loop completeness contract for `$chk_infer_binder` (`spec_240`) after `infer_type(bodyInst)`
    and `r2_lctx_restore(tok)`:
    - `isForall = 1` (`ForallE`): `ensure_sort` -> `level_mk_succ(0)` + `level_is_equiv` (+ `level_mk_imax` if not equiv) -> `expr_mk_sort`.
    - `isForall = 0` (`Lam`): `r2_abstract_range` -> `expr_mk_forall`. -/
def BinderUpContract {m0 g0 env} {m8 : ByteMem} {g8 : Nat → UInt32} {l3 e3 dRem : Nat}
    (S0 : CompleteState m0 g0 env) (e isForall bodyTy : UInt32) : Prop :=
  if isForall = 1 then
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [bodyTy], g8, m8, []⟩) VerticalF2.ensureSortInstrs
      (FuncPost (fun stE => ∃ bodyLvl : UInt32, stE.stack = [bodyLvl] ∧ ¬(toInt32 bodyLvl < 0) ∧
        Kernel.memSizeBytes ≤ stE.mem.sizeBytes ∧
        let domLvl := stE.mem.read32 (g0 10 + 4)
        ∃ bodyS1 : FuncBody, Decode.decodeBody rawBody_level_mk_succ = some bodyS1 ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [0], stE.globals, stE.mem, []⟩) bodyS1.instrs
          (FuncPost (fun stS1 => ∃ oneLvl : UInt32, stS1.stack = [oneLvl] ∧
            ∃ bodyEq : FuncBody, allKernelEnv FuncId.level_is_equiv = some { numParams := 2, numResults := 1, rawBytes := spec_42.rawBytes } ∧
            Decode.decodeBody spec_42.rawBytes = some bodyEq ∧
            WasmTriple allKernelEnv (fun st => st = ⟨initLocals [domLvl, oneLvl], stS1.globals, stS1.mem, []⟩) bodyEq.instrs
              (FuncPost (fun stEq => ∃ isEq : UInt32, stEq.stack = [isEq] ∧
                (isEq ≠ 0 →
                  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [bodyLvl], stEq.globals, stEq.mem, []⟩) exprMkSortInstrs
                    (FuncPost (fun stR => ∃ res : UInt32, res ≠ 0 ∧ stR.stack = [res] ∧
                      ArenaBudget stR.mem stR.globals l3 e3 dRem ∧
                      ∃ S3 : CompleteState stR.mem stR.globals env,
                        ArenaMono S0.f3.arena S3.f3.arena ∧ S3.f3.arena.exprValid res ∧
                        Spec.HasType env [] (S0.f3.arena.denoteExpr e) (S3.f3.arena.denoteExpr res)))) ∧
                (isEq = 0 →
                  ∃ bodyIm : FuncBody, allKernelEnv FuncId.level_mk_imax = some { numParams := 2, numResults := 1, rawBytes := spec_35.rawBytes } ∧
                  Decode.decodeBody spec_35.rawBytes = some bodyIm ∧
                  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [domLvl, bodyLvl], stEq.globals, stEq.mem, []⟩) bodyIm.instrs
                    (FuncPost (fun stIm => ∃ resLvl : UInt32, stIm.stack = [resLvl] ∧
                      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [resLvl], stIm.globals, stIm.mem, []⟩) exprMkSortInstrs
                        (FuncPost (fun stR => ∃ res : UInt32, res ≠ 0 ∧ stR.stack = [res] ∧
                          ArenaBudget stR.mem stR.globals l3 e3 dRem ∧
                          ∃ S3 : CompleteState stR.mem stR.globals env,
                            ArenaMono S0.f3.arena S3.f3.arena ∧ S3.f3.arena.exprValid res ∧
                            Spec.HasType env [] (S0.f3.arena.denoteExpr e) (S3.f3.arena.denoteExpr res))))))))))))
  else
    ∃ bodyAbs : FuncBody, allKernelEnv FuncId.r2_abstract_range = some { numParams := 3, numResults := 1, rawBytes := spec_136.rawBytes } ∧
    Decode.decodeBody spec_136.rawBytes = some bodyAbs ∧
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [bodyTy, 0, 1], g8, m8, []⟩) bodyAbs.instrs
      (FuncPost (fun stAbs => ∃ absTy : UInt32, stAbs.stack = [absTy] ∧
        ∃ AAbs : ArenaValid stAbs.mem stAbs.globals env [], ArenaMono S0.f3.arena AAbs ∧
        stAbs.mem.read32 (g0 10 + 4) = e ∧
        let nm := stAbs.mem.read32 (exprAddr e + 4)
        let domE := stAbs.mem.read32 (exprAddr e + 8)
        let bi := stAbs.mem.read32 (exprAddr e + 16)
        ∃ bodyMk : FuncBody, allKernelEnv FuncId.expr_mk_forall = some { numParams := 4, numResults := 1, rawBytes := spec_73.rawBytes } ∧
        Decode.decodeBody spec_73.rawBytes = some bodyMk ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [nm, domE, absTy, bi], stAbs.globals, stAbs.mem, []⟩) bodyMk.instrs
          (FuncPost (fun stR => ∃ res : UInt32, res ≠ 0 ∧ stR.stack = [res] ∧
            ArenaBudget stR.mem stR.globals l3 e3 dRem ∧
            ∃ S3 : CompleteState stR.mem stR.globals env,
              ArenaMono S0.f3.arena S3.f3.arena ∧ S3.f3.arena.exprValid res ∧
              Spec.HasType env [] (S0.f3.arena.denoteExpr e) (S3.f3.arena.denoteExpr res)))))

/-- Recursive callee completeness bundle for single-binder `$chk_infer_binder` (`spec_240`)
    on `allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
def BinderBodyContract {m g env} {l3 e3 dRem : Nat}
    (S : CompleteState m g env) (e isForall tok : UInt32) : Prop :=
  let gW := setAt g 10 (g 10 + 8)
  let nm := m.read32 (exprAddr e + 4)
  let domE := m.read32 (exprAddr e + 8)
  let bodyE := m.read32 (exprAddr e + 12)
  let bi := m.read32 (exprAddr e + 16)
  ∀ (mD : ByteMem), mD.sizeBytes = m.sizeBytes →
    (∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → mD.read8 x = m.read8 x) →
    (isForall = 0 → mD.read32 (g 10 + 4) = e) →
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [domE], gW, mD, []⟩) VerticalF2.chkInferSortInstrs
      (FuncPost (fun st1 => ∃ domLvl : UInt32, st1.stack = [domLvl] ∧ ¬(toInt32 domLvl < 0) ∧
        ∃ A1 : ArenaValid st1.mem st1.globals env [], ArenaMono S.f3.arena A1 ∧
        st1.mem.read32 (exprAddr e + 4) = nm ∧ st1.mem.read32 (exprAddr e + 16) = bi ∧
        (∀ (mS : ByteMem), mS.sizeBytes = st1.mem.sizeBytes →
          (∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → mS.read8 x = st1.mem.read8 x) →
          (isForall = 1 → mS.read32 (g 10 + 4) = domLvl) →
          ∃ bodyP : FuncBody, allKernelEnv FuncId.r2_lctx_push = some { numParams := 4, numResults := 1, rawBytes := spec_111.rawBytes } ∧
          Decode.decodeBody spec_111.rawBytes = some bodyP ∧
          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [nm, domE, 0, bi], st1.globals, mS, []⟩) bodyP.instrs
            (FuncPost (fun st2 => ∃ fid : UInt32, fid ≠ 0 ∧ st2.stack = [fid] ∧
              ∃ bodyFv : FuncBody, allKernelEnv FuncId.expr_mk_fvar = some { numParams := 1, numResults := 1, rawBytes := spec_65.rawBytes } ∧
              Decode.decodeBody spec_65.rawBytes = some bodyFv ∧
              WasmTriple allKernelEnv (fun st => st = ⟨initLocals [fid], st2.globals, st2.mem, []⟩) bodyFv.instrs
                (FuncPost (fun st3 => ∃ fvE : UInt32, st3.stack = [fvE] ∧
                  Kernel.memSizeBytes ≤ st3.mem.sizeBytes ∧ st3.mem.read32 (exprAddr e + 12) = bodyE ∧
                  ∀ (mW : ByteMem), mW.sizeBytes = st3.mem.sizeBytes → mW.read32 (g 10) = fvE →
                    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [bodyE, g 10, 1], st3.globals, mW, []⟩)
                      body_chk_inst_if_loose.instrs
                      (FuncPost (fun st4 => ∃ bodyInst : UInt32, bodyInst ≠ 0 ∧ st4.stack = [bodyInst] ∧
                        ∃ bodyI : FuncBody, Decode.decodeBody rawBody_infer_type = some bodyI ∧
                        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [bodyInst], st4.globals, st4.mem, []⟩) bodyI.instrs
                          (FuncPost (fun st5 => ∃ bodyTy : UInt32, bodyTy ≠ 0 ∧ st5.stack = [bodyTy] ∧
                            ∃ bodyR : FuncBody, allKernelEnv FuncId.r2_lctx_restore = some { numParams := 1, numResults := 0, rawBytes := spec_116.rawBytes } ∧
                            Decode.decodeBody spec_116.rawBytes = some bodyR ∧
                            WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tok], setAt st5.globals 6 0, st5.mem, []⟩) bodyR.instrs
                              (FuncPost (fun st6 => st6.stack = [] ∧
                                BinderUpContract (l3 := l3) (e3 := e3) (dRem := dRem) (m8 := st6.mem) (g8 := st6.globals) S e isForall bodyTy)))))))))))))

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$chk_infer_binder` (`spec_240`, `chkInferBinderInstrs`) Body Completeness**
    on `allKernelEnv` for BOTH `Lam` (`isForall = 0`, `tag = 5`) and `ForallE` (`isForall = 1`, `tag = 6`)
    under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
theorem chk_infer_binder_body_complete_allKernelEnv
    {m g env l1 e1 l3 e3 dRem} (S : CompleteState m g env) (B : ArenaBudget m g l1 e1 dRem)
    {e isForall : UInt32} (heV : S.f3.arena.exprValid e)
    (htag : (isForall = 0 ∧ m.read32 (exprAddr e) = 5) ∨ (isForall = 1 ∧ m.read32 (exprAddr e) = 6))
    (hBodyNotSame : m.read32 (exprAddr (m.read32 (exprAddr e + 12))) ≠ (if isForall = 1 then 6 else 5))
    (hSpLo : 0x3B000000 ≤ (g 10).toNat) (hSpHi : (g 10).toNat + 8 ≤ 1006632944)
    (hG41 : g 41 = 0)
    (hSave : ∃ bodyS : FuncBody, allKernelEnv FuncId.r2_lctx_save = some { numParams := 0, numResults := 1, rawBytes := spec_115.rawBytes } ∧
      Decode.decodeBody spec_115.rawBytes = some bodyS ∧
      ∃ tok : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [], g, m, []⟩) bodyS.instrs
        (FuncPost (fun st' => st'.stack = [tok] ∧ st'.globals = g ∧ st'.mem = m)) ∧
      BinderBodyContract (l3 := l3) (e3 := e3) (dRem := dRem) S e isForall tok) :
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [e, isForall], g, m, []⟩)
      chkInferBinderInstrs
      (FuncPost (fun st' =>
        ∃ ty : UInt32, ty ≠ 0 ∧ st'.stack = [ty] ∧
          ArenaBudget st'.mem st'.globals l3 e3 dRem ∧
          ∃ S' : CompleteState st'.mem st'.globals env,
            ArenaMono S.f3.arena S'.f3.arena ∧ S'.f3.arena.exprValid ty ∧
            Spec.HasType env [] (S.f3.arena.denoteExpr e) (S'.f3.arena.denoteExpr ty))) := by
  have h30 : allKernelEnv FuncId.level_mk_succ = some { numParams := 1, numResults := 1, rawBytes := rawBody_level_mk_succ } := subVertical_allKernelEnv.get (by decide) rfl
  have h66 : allKernelEnv FuncId.expr_mk_sort = some { numParams := 1, numResults := 1, rawBytes := rawBody_expr_mk_sort } := subVertical_allKernelEnv.get (by decide) rfl
  have h206 : allKernelEnv FuncId.chk_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := subVertical_allKernelEnv.get (by decide) rfl
  have h207 : allKernelEnv FuncId.chk_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a } := subVertical_allKernelEnv.get (by decide) rfl
  have h208 : allKernelEnv FuncId.chk_expr_b = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_b } := subVertical_allKernelEnv.get (by decide) rfl
  have h209 : allKernelEnv FuncId.chk_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_c } := subVertical_allKernelEnv.get (by decide) rfl
  have h210 : allKernelEnv FuncId.chk_expr_d = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_d } := subVertical_allKernelEnv.get (by decide) rfl
  have h226 : allKernelEnv FuncId.ensure_sort = some { numParams := 1, numResults := 1, rawBytes := rawBody_ensure_sort } := subVertical_allKernelEnv.get (by decide) rfl
  have h235 : allKernelEnv FuncId.chk_infer_sort = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_sort } := subVertical_allKernelEnv.get (by decide) rfl
  have h236 : allKernelEnv FuncId.chk_inst_if_loose = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_inst_if_loose } := rfl
  have h244 : allKernelEnv FuncId.infer_type = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := subVertical_allKernelEnv.get (by decide) rfl
  have hTarget : m.read32 (exprAddr e) = (if isForall = 1 then 6 else 5) := by
    rcases htag with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simpa using h
  have hSelect : (if isForall = 0 then (5 : UInt32) else 6) = (if isForall = 1 then 6 else 5) := by
    rcases htag with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hdomBody : S.f3.arena.exprValid (m.read32 (exprAddr e + 8)) ∧ S.f3.arena.exprValid (m.read32 (exprAddr e + 12)) := by
    have hs := S.f3.arena.expr_node_spec e heV
    cases hd : S.f3.arena.denoteExpr e <;> rw [hd] at hs
    · exact absurd hs.1 (by rcases htag with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide)
    · exact absurd hs.1 (by rcases htag with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide)
    · exact absurd hs.1 (by rcases htag with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide)
    · exact absurd hs.1 (by rcases htag with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide)
    · exact absurd hs.1 (by rcases htag with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide)
    · exact ⟨hs.2.2.1, hs.2.2.2.2.1⟩
    · exact ⟨hs.2.2.1, hs.2.2.2.2.1⟩
    · exact absurd hs.1 (by rcases htag with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide)
    · exact absurd hs.1 (by rcases htag with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide)
    · exact absurd hs.1 (by rcases htag with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide)
    · exact absurd hs.1 (by rcases htag with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide)
    · exact absurd hs.1 (by rcases htag with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide)
  obtain ⟨hdomV, hbodyV⟩ := hdomBody
  obtain ⟨bodyS, h115, hdecS, tok, hTrS, hContract⟩ := hSave
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hmax : exprMaxEntries = 20971519 := rfl
  have heLt := S.f3.arena.expr_valid_lt e heV
  have hea := exprAddr_toNat e heLt
  let tagT : UInt32 := if isForall = 1 then 6 else 5
  rintro _ rfl; unfold chkInferBinderInstrs FuncPost
  apply wp_globalGet; apply wp_localSet; apply wp_globalGet; apply wp_localSet
  refine wp_call h115 hdecS (by rfl) (hTrS _ rfl) ?_
  rintro stS ⟨hstkS, hgS, hmS⟩; refine ⟨[tok], by simp [hstkS, takeResults], ?_⟩; rw [hgS, hmS]
  apply wp_localSet; apply wp_i32Const; apply wp_i32Const; apply wp_localGet; apply wp_select; apply wp_localSet
  apply wp_localGet; apply wp_localSet; apply wp_i32Const; apply wp_localSet
  -- Count loop (1 iteration)
  apply wp_block
  let cntInv : StatePred := fun s =>
    s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧ s.locals 0 = e ∧ s.locals 1 = isForall ∧
    s.locals 2 = g 10 ∧ s.locals 4 = g 6 ∧ s.locals 8 = tagT ∧ s.locals 15 = tok ∧
    ((s.locals 5 = e ∧ s.locals 6 = 0) ∨ (s.locals 5 = m.read32 (exprAddr e + 12) ∧ s.locals 6 = 1))
  refine wp_loop cntInv (fun s => if s.locals 6 = 0 then 1 else 0) ?_ ?_
  · exact ⟨rfl, rfl, rfl, by simp [setAt, initLocals], by simp [setAt, initLocals], by simp [setAt], by simp [setAt],
      by simp [setAt, initLocals, tagT, hSelect], by simp [setAt],
      Or.inl ⟨by simp [setAt, initLocals], by simp [setAt]⟩⟩
  · intro _ s ⟨⟨hgs, hms', hstks, hl0, hl1, hl2, hl4, hl8, hl15, hcase⟩, hmeas⟩
    rcases s with ⟨loc, gs, ms, stks⟩; dsimp only at hgs hms' hstks hl0 hl1 hl2 hl4 hl8 hl15 hcase hmeas
    cases hgs; cases hms'; cases hstks
    rcases hcase with ⟨hl5, hl6⟩ | ⟨hl5, hl6⟩
    · apply wp_localGet; rw [hl5]
      refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' S.f3.arena heV 0 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stT ⟨hstkT, hgT, hmT⟩; rw [show m.read32 (exprAddr e + 0) = tagT by simpa [tagT] using hTarget] at hstkT
      refine ⟨[tagT], by simp [hstkT, takeResults], ?_⟩; rw [hgT, hmT]
      apply wp_localGet; rw [hl8]; apply wp_i32Ne
      refine wp_brIf (fun h => by simp [boolToU32] at h) (fun _ => ?_)
      apply wp_localGet; rw [hl6]; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
      apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl5]
      refine wp_call h209 decode_chk_expr_c (by rfl) (chk_expr_field_triple' S.f3.arena heV 12 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stC ⟨hstkC, hgC, hmC⟩; refine ⟨[m.read32 (exprAddr e + 12)], by simp [hstkC, takeResults], ?_⟩; rw [hgC, hmC]
      apply wp_localSet; apply wp_br; wasm_norm
      exact ⟨⟨rfl, rfl, rfl, by simp [setAt, hl0], by simp [setAt, hl1], by simp [setAt, hl2], by simp [setAt, hl4],
        by simp [setAt, hl8], by simp [setAt, hl15], Or.inr ⟨by simp [setAt], by simp [setAt]⟩⟩,
        by simp [hl6] at hmeas ⊢; omega⟩
    · apply wp_localGet; rw [hl5]
      refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' S.f3.arena hbodyV 0 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stT ⟨hstkT, hgT, hmT⟩
      refine ⟨[m.read32 (exprAddr (m.read32 (exprAddr e + 12)) + 0)], by simp [hstkT, takeResults], ?_⟩; rw [hgT, hmT]
      apply wp_localGet; rw [hl8]; apply wp_i32Ne
      have hneT : m.read32 (exprAddr (m.read32 (exprAddr e + 12)) + 0) ≠ tagT := by simpa [tagT] using hBodyNotSame
      refine wp_brIf (fun _ => ?_) (fun h => by
        have hbt : (m.read32 (exprAddr (m.read32 (exprAddr e + 12)) + 0) != tagT) = true := by rw [bne_iff_ne]; exact hneT
        rw [hbt] at h; simp [boolToU32] at h)
      have h2s : (2 : UInt32) &&& 31 = 2 := by decide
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
      wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl2, hl6]
      have hnotGt : ¬((1006632944 : UInt32) < g 10 + ((1 : UInt32) <<< (2 &&& 31)) + ((1 : UInt32) <<< (2 &&& 31))) := by
        rw [UInt32.lt_iff_toNat_lt, hsp8]; have : (1006632944 : UInt32).toNat = 1006632944 := rfl; omega
      apply wp_ifElse_false (by rw [decide_eq_false hnotGt]; decide); apply wp_nil
      apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_globalSet
      wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl6, hsp8Eq]
      -- Inner block
      apply wp_block
      apply wp_localGet; apply wp_localSet; apply wp_i32Const; apply wp_localSet
      -- Down loop (1 iteration)
      apply wp_block
      let gW := setAt g 10 (g 10 + 8)
      obtain ⟨S_gW, hMono_gW⟩ := completeState_of_workStackB_mod (g' := gW) S B rfl
        (fun k hk => by dsimp [gW, setAt]; rw [beq_false_of_ne hk]; rfl) (fun _ _ => rfl)
      let downPost : ByteState → Prop := fun stD =>
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [m.read32 (exprAddr e + 12), g 10, 1], stD.globals, stD.mem, []⟩)
          body_chk_inst_if_loose.instrs
          (FuncPost (fun st4 => ∃ bodyInst : UInt32, bodyInst ≠ 0 ∧ st4.stack = [bodyInst] ∧
            ∃ bodyI : FuncBody, Decode.decodeBody rawBody_infer_type = some bodyI ∧
            WasmTriple allKernelEnv (fun st => st = ⟨initLocals [bodyInst], st4.globals, st4.mem, []⟩) bodyI.instrs
              (FuncPost (fun st5 => ∃ bodyTy : UInt32, bodyTy ≠ 0 ∧ st5.stack = [bodyTy] ∧
                ∃ bodyR : FuncBody, allKernelEnv FuncId.r2_lctx_restore = some { numParams := 1, numResults := 0, rawBytes := spec_116.rawBytes } ∧
                Decode.decodeBody spec_116.rawBytes = some bodyR ∧
                WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tok], setAt st5.globals 6 0, st5.mem, []⟩) bodyR.instrs
                  (FuncPost (fun st6 => st6.stack = [] ∧
                    BinderUpContract (l3 := l3) (e3 := e3) (dRem := dRem) (m8 := st6.mem) (g8 := st6.globals) S e isForall bodyTy))))))
      let downInv : StatePred := fun sd =>
        sd.stack = [] ∧ sd.locals 1 = isForall ∧ sd.locals 2 = g 10 ∧ sd.locals 3 = g 10 + 4 ∧
        sd.locals 4 = g 6 ∧ sd.locals 6 = 1 ∧ sd.locals 15 = tok ∧
        ((sd.globals = gW ∧ sd.mem = m ∧ sd.locals 5 = e ∧ sd.locals 7 = 0) ∨
         (sd.locals 5 = m.read32 (exprAddr e + 12) ∧ sd.locals 7 = 1 ∧ downPost sd))
      refine wp_loop downInv (fun sd => if sd.locals 7 = 0 then 1 else 0) ?_ ?_
      · exact ⟨rfl, by simp [setAt, hl1], by simp [setAt, hl2], by simp [setAt, hl2, hl6, hsp4Eq],
          by simp [setAt, hl4], by simp [setAt, hl6], by simp [setAt, hl15],
          Or.inl ⟨rfl, rfl, by simp [setAt, hl0], by simp [setAt]⟩⟩
      · intro _ sd ⟨⟨hdstk, hdl1, hdl2, hdl3, hdl4, hdl6, hdl15, hdcase⟩, hdmeas⟩
        rcases sd with ⟨dloc, dgs, dms, dstks⟩; dsimp only at hdstk hdl1 hdl2 hdl3 hdl4 hdl6 hdl15 hdcase hdmeas; cases hdstk
        rcases hdcase with ⟨hdg, hdm, hdl5, hdl7⟩ | ⟨hdl5, hdl7, hdp⟩
        · cases hdg; cases hdm
          apply wp_localGet; apply wp_localGet; apply wp_i32GeU; rw [hdl7, hdl6]
          refine wp_brIf (fun h => by simp [boolToU32] at h) (fun _ => ?_)
          have heV_gW : S_gW.f3.arena.exprValid e := (hMono_gW.1 e heV).1
          have hdomV_gW : S_gW.f3.arena.exprValid (m.read32 (exprAddr e + 8)) := (hMono_gW.1 _ hdomV).1
          apply wp_localGet; rw [hdl5]
          refine wp_call h208 decode_chk_expr_b (by rfl) (chk_expr_field_triple' S_gW.f3.arena heV_gW 8 ⟨rfl, by decide⟩ _ rfl) ?_
          rintro stB ⟨hstkB, hgB, hmB⟩; refine ⟨[m.read32 (exprAddr e + 8)], by simp [hstkB, takeResults], ?_⟩; rw [hgB, hmB]
          apply wp_localGet; apply wp_localGet; rw [hdl2, hdl7]
          refine wp_call h236 Generated.Decoded.decode_chk_inst_if_loose (by rfl) (chk_inst_if_loose_zero_triple subVertical_allKernelEnv S_gW.f3.arena hdomV_gW _ rfl) ?_
          rintro stIL ⟨hstkIL, hgIL, hmIL⟩; refine ⟨[m.read32 (exprAddr e + 8)], by simp [hstkIL, takeResults], ?_⟩; rw [hgIL, hmIL]
          apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; wasm_norm
          refine wp_brIf (fun h => by rw [beq_false_of_ne (S.f3.arena.expr_valid_ne0 _ hdomV)] at h; simp [boolToU32] at h) (fun _ => ?_)
          -- Branch on `isForall` (1 = ForallE, 0 = Lam): both run `chk_infer_sort(domE)` and store at `g 10 + 4`!
          have h0s : ((0 : UInt32) <<< (2 &&& 31)) = 0 := by decide
          have hsp4N : (g 10 + 4).toNat = (g 10).toNat + 4 := by
            rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
          let afterSort := fun (mS : ByteMem) (gS : Nat → UInt32) (AS : ArenaValid mS gS env []) (hMonoS : ArenaMono S.f3.arena AS)
              (hnmS : mS.read32 (exprAddr e + 4) = m.read32 (exprAddr e + 4))
              (hbiS : mS.read32 (exprAddr e + 16) = m.read32 (exprAddr e + 16))
              (hPush : ∃ bodyP : FuncBody, allKernelEnv FuncId.r2_lctx_push = some { numParams := 4, numResults := 1, rawBytes := spec_111.rawBytes } ∧
                Decode.decodeBody spec_111.rawBytes = some bodyP ∧
                WasmTriple allKernelEnv (fun st => st = ⟨initLocals [m.read32 (exprAddr e + 4), m.read32 (exprAddr e + 8), 0, m.read32 (exprAddr e + 16)], gS, mS, []⟩) bodyP.instrs
                  (FuncPost (fun st2 => ∃ fid : UInt32, fid ≠ 0 ∧ st2.stack = [fid] ∧
                    ∃ bodyFv : FuncBody, allKernelEnv FuncId.expr_mk_fvar = some { numParams := 1, numResults := 1, rawBytes := spec_65.rawBytes } ∧
                    Decode.decodeBody spec_65.rawBytes = some bodyFv ∧
                    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [fid], st2.globals, st2.mem, []⟩) bodyFv.instrs
                      (FuncPost (fun st3 => ∃ fvE : UInt32, st3.stack = [fvE] ∧
                        Kernel.memSizeBytes ≤ st3.mem.sizeBytes ∧ st3.mem.read32 (exprAddr e + 12) = m.read32 (exprAddr e + 12) ∧
                        ∀ (mW : ByteMem), mW.sizeBytes = st3.mem.sizeBytes → mW.read32 (g 10) = fvE →
                          downPost ⟨fun _ => 0, st3.globals, mW, []⟩)))))
              (locS : Nat → UInt32) (hs1 : locS 1 = isForall) (hs2 : locS 2 = g 10) (hs3 : locS 3 = g 10 + 4)
              (hs4 : locS 4 = g 6) (hs5 : locS 5 = e) (hs6 : locS 6 = 1) (hs7 : locS 7 = 0)
              (hs9 : locS 9 = m.read32 (exprAddr e + 8)) (hs15 : locS 15 = tok) =>
            WasmWP allKernelEnv
              [.localGet 5, .call FuncId.chk_expr_a, .localGet 9, .i32Const 0, .localGet 5, .call FuncId.chk_expr_d,
               .call FuncId.r2_lctx_push, .localSet 12, .localGet 12, .i32Eqz, .brIf 2,
               .localGet 2, .localGet 7, .i32Const 2, .i32Shl, .i32Add, .localGet 12, .call FuncId.expr_mk_fvar, .i32Store 2 0,
               .localGet 5, .call FuncId.chk_expr_c, .localSet 5, .localGet 7, .i32Const 1, .i32Add, .localSet 7, .br 0]
              ⟨locS, gS, mS, []⟩
              (fun c s' => match c with
                | .br 0 => downInv s' ∧ (if s'.locals 7 = 0 then 1 else 0) < (if dloc 7 = 0 then 1 else 0)
                | _ => False)
          have hAfterSortRun : ∀ mS gS AS hMonoS hnmS hbiS hPush locS hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs9 hs15,
              afterSort mS gS AS hMonoS hnmS hbiS hPush locS hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs9 hs15 := by
            intro mS gS AS hMonoS hnmS hbiS hPush locS hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs9 hs15
            dsimp only [afterSort]
            obtain ⟨bodyP, h111, hdecP, hTrP⟩ := hPush
            have heVS : AS.exprValid e := (hMonoS.1 e heV).1
            apply wp_localGet; rw [hs5]
            refine wp_call h207 decode_chk_expr_a (by rfl) (chk_expr_field_triple' AS heVS 4 ⟨rfl, by decide⟩ _ rfl) ?_
            rintro stA ⟨hstkA, hgA, hmA⟩; rw [hnmS] at hstkA; refine ⟨[m.read32 (exprAddr e + 4)], by simp [hstkA, takeResults], ?_⟩; rw [hgA, hmA]
            apply wp_localGet; rw [hs9]; apply wp_i32Const; apply wp_localGet; rw [hs5]
            refine wp_call h210 decode_chk_expr_d (by rfl) (chk_expr_field_triple' AS heVS 16 ⟨rfl, by decide⟩ _ rfl) ?_
            rintro stD ⟨hstkD, hgD, hmD⟩; rw [hbiS] at hstkD; refine ⟨[m.read32 (exprAddr e + 16)], by simp [hstkD, takeResults], ?_⟩; rw [hgD, hmD]
            refine wp_call h111 hdecP (by rfl) (hTrP _ rfl) ?_
            rintro st2 ⟨fid, hfid0, hstk2, bodyFv, h65, hdecFv, hTrFv⟩
            refine ⟨[fid], by simp [hstk2, takeResults], ?_⟩
            apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; wasm_norm
            refine wp_brIf (fun h => by rw [beq_false_of_ne hfid0] at h; simp [boolToU32] at h) (fun _ => ?_)
            apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
            apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hs2, hs7, h0s, UInt32.add_zero]
            refine wp_call h65 hdecFv (by rfl) (hTrFv _ rfl) ?_
            rintro st3 ⟨fvE, hstk3, hsz3, hbody3, hAfterW⟩
            refine ⟨[fvE], by simp [hstk3, takeResults], ?_⟩
            apply wp_i32Store0 (by omega); intro mW hmW
            have hszW := ByteMem.store32_sizeBytes hmW
            have hfvW : mW.read32 (g 10) = fvE := read32_store32_self' hmW (by omega)
            have hbodyW : mW.read32 (exprAddr e + 12) = m.read32 (exprAddr e + 12) := by
              have h12 : (exprAddr e + 12).toNat = 0x06800000 + e.toNat * 32 + 12 := by
                rw [UInt32.toNat_add, hea]; have : (12 : UInt32).toNat = 12 := rfl; omega
              have hdisj : ∀ k : UInt32, k.toNat < 4 → mW.read8 (exprAddr e + 12 + k) = st3.mem.read8 (exprAddr e + 12 + k) := fun k hk =>
                ByteMem.read8_store32_disjoint hmW (by omega) (Or.inl (by rw [UInt32.toNat_add, h12, Nat.mod_eq_of_lt (by omega)]; omega))
              have hEq : mW.read32 (exprAddr e + 12) = st3.mem.read32 (exprAddr e + 12) := by
                unfold ByteMem.read32; have h0 := hdisj 0 (by decide); simp only [UInt32.add_zero] at h0
                rw [h0, hdisj 1 (by decide), hdisj 2 (by decide), hdisj 3 (by decide)]
              rw [hEq, hbody3]
            have hTrC : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], st3.globals, mW, []⟩)
                (exprFieldInstrs 0x0680000C)
                (FuncPost (fun st' => st'.stack = [m.read32 (exprAddr e + 12)] ∧ st'.globals = st3.globals ∧ st'.mem = mW)) := by
              rintro _ rfl; unfold exprFieldInstrs FuncPost; apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; wasm_norm
              have h5s : (5 : UInt32) &&& 31 = 5 := by decide
              have hEqC : (0x0680000C : UInt32) + e <<< (5 &&& 31) = exprAddr e + 12 := by
                rw [h5s]; apply u32_eq_of_toNat
                have hsh : (e <<< 5).toNat = e.toNat * 32 := by
                  rw [UInt32.toNat_shiftLeft]; have : (5 : UInt32).toNat % 32 = 5 := by decide
                  rw [this, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
                rw [UInt32.toNat_add, UInt32.toNat_add, hsh, hea]
                have h12n : (12 : UInt32).toNat = 12 := rfl; have hb : (0x0680000C : UInt32).toNat = 0x0680000C := rfl
                rw [h12n, hb, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              rw [hEqC]; have h12n : (12 : UInt32).toNat = 12 := rfl
              apply wp_i32Load0 (by rw [UInt32.toNat_add, hea, h12n, Nat.mod_eq_of_lt (by omega), hszW]; omega); apply wp_nil
              exact ⟨Or.inl rfl, by rw [hbodyW], rfl, rfl⟩
            apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hs5]
            refine wp_call h209 decode_chk_expr_c (by rfl) (hTrC _ rfl) ?_
            rintro stC ⟨hstkC, hgC, hmC⟩; refine ⟨[m.read32 (exprAddr e + 12)], by simp [hstkC, takeResults], ?_⟩; rw [hgC, hmC]
            apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet; apply wp_br; wasm_norm
            exact ⟨⟨rfl, by simp [setAt, hs1], by simp [setAt, hs2], by simp [setAt, hs3], by simp [setAt, hs4],
              by simp [setAt, hs6], by simp [setAt, hs15],
              Or.inr ⟨by simp [setAt], by simp [setAt, hs7], hAfterW mW hszW hfvW⟩⟩, by simp [hs7, hdl7]⟩
          apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl1]
          rcases htag with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · -- `isForall = 0` (`Lam`): store `e` at `g 10 + 4`, check `g 41 == 0`, call `chk_infer_sort(domE)`
            apply wp_ifElse_false (by decide)
            apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localGet
            wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl3, hdl7, hdl5, h0s, UInt32.add_zero]
            have hszM := S.f3.arena.mem_size
            apply wp_i32Store0 (by omega); intro mD hmD
            have hszD := ByteMem.store32_sizeBytes hmD
            have hmemD : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → mD.read8 x = m.read8 x := fun x hx =>
              ByteMem.read8_store32_disjoint hmD (by omega) (by omega)
            have heD_sp4 : mD.read32 (g 10 + 4) = e := read32_store32_self' hmD (by omega)
            apply wp_globalGet; apply wp_i32Eqz
            have hgW41 : gW 41 = 0 := by simp [gW, setAt, hG41]
            rw [hgW41]; apply wp_ifElse_true (by decide)
            apply wp_localGet; wasm_norm
            refine wp_call h235 VerticalF2.decode_chk_infer_sort (by rfl) (hContract mD hszD hmemD (fun _ => heD_sp4) _ rfl) ?_
            rintro st1 ⟨domLvl, hstk1, hdomNN, A1, hMono1, hnm1, hbi1, hPush1⟩
            refine ⟨[domLvl], by simp [hstk1, takeResults], ?_⟩
            apply wp_i32Const; apply wp_i32LtS
            refine wp_brIf (fun h => by have h0 : toInt32 0 = 0 := rfl; rw [h0] at h; simp [hdomNN, boolToU32] at h) (fun _ => ?_)
            apply wp_nil; apply wp_nil
            refine wp_conseq (hAfterSortRun st1.mem st1.globals A1 hMono1 hnm1 hbi1
              (hPush1 st1.mem rfl (fun _ _ => rfl) (fun h => by cases h))
              (setAt dloc 9 (m.read32 (exprAddr e + 8)))
              (by simp [setAt, hdl1]) (by simp [setAt, hdl2]) (by simp [setAt, hdl3]) (by simp [setAt, hdl4])
              (by simp [setAt, hdl5]) (by simp [setAt, hdl6]) (by simp [setAt, hdl7]) (by simp [setAt]) (by simp [setAt, hdl15])) ?_
            rintro c s' h; cases c with
            | br n => cases n with | zero => exact ⟨h.1, by rw [← hdmeas]; exact h.2⟩ | succ _ => cases h
            | _ => cases h
          · -- `isForall = 1` (`ForallE`): call `chk_infer_sort(domE)`, store `domLvl` at `g 10 + 4`
            apply wp_ifElse_true (by decide)
            apply wp_localGet; wasm_norm
            refine wp_call h235 VerticalF2.decode_chk_infer_sort (by rfl) (hContract m rfl (fun _ _ => rfl) (fun h => by cases h) _ rfl) ?_
            rintro st1 ⟨domLvl, hstk1, hdomNN, A1, hMono1, hnm1, hbi1, hPush1⟩
            refine ⟨[domLvl], by simp [hstk1, takeResults], ?_⟩
            apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32LtS; wasm_norm
            refine wp_brIf (fun h => by have h0 : toInt32 0 = 0 := rfl; rw [h0] at h; simp [hdomNN, boolToU32] at h) (fun _ => ?_)
            apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localGet
            wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl3, hdl7, h0s, UInt32.add_zero]
            have hsz1 := A1.mem_size
            apply wp_i32Store0 (by omega); intro mS hmS
            have hszS := ByteMem.store32_sizeBytes hmS
            have hmemS : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → mS.read8 x = st1.mem.read8 x := fun x hx =>
              ByteMem.read8_store32_disjoint hmS (by omega) (by omega)
            have hdl_sp4 : mS.read32 (g 10 + 4) = domLvl := read32_store32_self' hmS (by omega)
            let AS : ArenaValid mS st1.globals env [] :=
              Proofs.InferAppBinder.ArenaValid.of_workStackB_mod A1 hszS (fun _ _ => rfl) hmemS
            have hMonoS : ArenaMono S.f3.arena AS := hMono1.trans ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩
            have hagS : memAgreeOn st1.mem mS 0x2C 0x3B000000 := fun x _ h2 => (hmemS x (Or.inl h2)).symm
            have h4n : (4 : UInt32).toNat = 4 := rfl; have h16n : (16 : UInt32).toNat = 16 := rfl
            have hnmS : mS.read32 (exprAddr e + 4) = m.read32 (exprAddr e + 4) := by
              rw [← hnm1]; exact (read32_eq_of_memAgreeOn hagS (c := exprAddr e + 4)
                (by rw [UInt32.toNat_add, hea, h4n, Nat.mod_eq_of_lt (by omega)]; omega)
                (by rw [UInt32.toNat_add, hea, h4n, Nat.mod_eq_of_lt (by omega)]; omega)
                (by rw [UInt32.toNat_add, hea, h4n, Nat.mod_eq_of_lt (by omega)]; omega)).symm
            have hbiS : mS.read32 (exprAddr e + 16) = m.read32 (exprAddr e + 16) := by
              rw [← hbi1]; exact (read32_eq_of_memAgreeOn hagS (c := exprAddr e + 16)
                (by rw [UInt32.toNat_add, hea, h16n, Nat.mod_eq_of_lt (by omega)]; omega)
                (by rw [UInt32.toNat_add, hea, h16n, Nat.mod_eq_of_lt (by omega)]; omega)
                (by rw [UInt32.toNat_add, hea, h16n, Nat.mod_eq_of_lt (by omega)]; omega)).symm
            apply wp_nil
            refine wp_conseq (hAfterSortRun mS st1.globals AS hMonoS hnmS hbiS
              (hPush1 mS hszS hmemS (fun _ => hdl_sp4))
              (setAt (setAt dloc 9 (m.read32 (exprAddr e + 8))) 10 domLvl)
              (by simp [setAt, hdl1]) (by simp [setAt, hdl2]) (by simp [setAt, hdl3]) (by simp [setAt, hdl4])
              (by simp [setAt, hdl5]) (by simp [setAt, hdl6]) (by simp [setAt, hdl7]) (by simp [setAt]) (by simp [setAt, hdl15])) ?_
            rintro c s' h; cases c with
            | br n => cases n with | zero => exact ⟨h.1, by rw [← hdmeas]; exact h.2⟩ | succ _ => cases h
            | _ => cases h
        · -- Down loop exit (`i = 1 ≥ 1`): instantiate body, infer bodyTy, restore lctx, run up-loop!
          apply wp_localGet; apply wp_localGet; apply wp_i32GeU; rw [hdl7, hdl6]
          refine wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32] at h)
          apply wp_localGet; apply wp_localGet; apply wp_localGet; rw [hdl5, hdl2, hdl6]
          refine wp_call h236 Generated.Decoded.decode_chk_inst_if_loose (by rfl) (hdp _ rfl) ?_
          rintro st4 ⟨bodyInst, hbi0, hstk4, bodyI, hdecI, hTrBody⟩
          refine ⟨[bodyInst], by simp [hstk4, takeResults], ?_⟩
          apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; wasm_norm
          refine wp_brIf (fun h => by rw [beq_false_of_ne hbi0] at h; simp [boolToU32] at h) (fun _ => ?_)
          apply wp_localGet; wasm_norm
          refine wp_call h244 hdecI (by rfl) (hTrBody _ rfl) ?_
          rintro st5 ⟨bodyTy, hbt0, hstk5, bodyR, h116, hdecR, hTrR⟩
          refine ⟨[bodyTy], by simp [hstk5, takeResults], ?_⟩
          apply wp_localSet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl4, B.lctxEmpty]
          apply wp_globalSet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl15]
          refine wp_call h116 hdecR (by rfl) (hTrR _ rfl) ?_
          rintro st6 ⟨_, hUp⟩; refine ⟨[], by simp [takeResults], ?_⟩
          apply wp_localGet; apply wp_i32Eqz; wasm_norm
          refine wp_brIf (fun h => by rw [beq_false_of_ne hbt0] at h; simp [boolToU32] at h) (fun _ => ?_)
          have h0s : ((0 : UInt32) <<< (2 &&& 31)) = 0 := by decide
          have h1m1 : (1 : UInt32) - 1 = 0 := rfl
          have hsp4N : (g 10 + 4).toNat = (g 10).toNat + 4 := by
            rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
          apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl1]
          rcases htag with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · -- `isForall = 0` (`Lam` up-loop): `r2_abstract_range` + 1-iter `expr_mk_forall`!
            apply wp_ifElse_false (by decide)
            dsimp only [BinderUpContract] at hUp; simp only [show ((0 : UInt32) = 1) = False by decide, ↓reduceIte] at hUp
            obtain ⟨bodyAbs, h136, hdecAbs, hTrAbs⟩ := hUp
            apply wp_localGet; apply wp_localGet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl4, hdl6, B.lctxEmpty]
            refine wp_call h136 hdecAbs (by rfl) (hTrAbs _ rfl) ?_
            rintro stAbs ⟨absTy, hstkAbs, AAbs, hMonoAbs, heSp4, bodyMk, h73, hdecMk, hTrMk⟩
            refine ⟨[absTy], by simp [hstkAbs, takeResults], ?_⟩
            apply wp_localSet; apply wp_localGet; apply wp_localSet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl6]
            apply wp_block
            let lamUpInv : StatePred := fun su =>
              su.stack = [] ∧ su.locals 2 = g 10 ∧ su.locals 3 = g 10 + 4 ∧
              ((su.globals = stAbs.globals ∧ su.mem = stAbs.mem ∧ su.locals 7 = 1 ∧ su.locals 13 = absTy) ∨
               (su.locals 7 = 0 ∧ su.locals 13 ≠ 0 ∧ ArenaBudget su.mem su.globals l3 e3 dRem ∧
                ∃ S3 : CompleteState su.mem su.globals env,
                  ArenaMono S.f3.arena S3.f3.arena ∧ S3.f3.arena.exprValid (su.locals 13) ∧
                  Spec.HasType env [] (S.f3.arena.denoteExpr e) (S3.f3.arena.denoteExpr (su.locals 13))))
            refine wp_loop lamUpInv (fun su => if su.locals 7 = 0 then 0 else 1) ?_ ?_
            · exact ⟨rfl, by simp [setAt, hdl2], by simp [setAt, hdl3], Or.inl ⟨rfl, rfl, by simp [setAt], by simp [setAt]⟩⟩
            · intro _ su ⟨⟨hustk, hul2, hul3, hucase⟩, humeas⟩
              rcases su with ⟨uloc, ugs, ums, ustks⟩; dsimp only at hustk hul2 hul3 hucase humeas; cases hustk
              rcases hucase with ⟨hug, hum, hul7, hul13⟩ | ⟨hul7, hul13_0, B3, S3, hMono3, hresV3, hTyp3⟩
              · cases hug; cases hum
                apply wp_localGet; rw [hul7]; apply wp_i32Eqz
                refine wp_brIf (fun h => by simp [boolToU32] at h) (fun _ => ?_)
                apply wp_localGet; rw [hul7]; apply wp_i32Const; apply wp_i32Sub; apply wp_localSet
                have hszAbs := AAbs.mem_size; have heVAbs := (hMonoAbs.1 e heV).1
                apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
                wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hul3, h1m1, h0s, UInt32.add_zero]
                apply wp_i32Load0 (by omega); rw [heSp4]; apply wp_localSet
                apply wp_localGet; wasm_norm
                refine wp_call h207 decode_chk_expr_a (by rfl) (chk_expr_field_triple' AAbs heVAbs 4 ⟨rfl, by decide⟩ _ rfl) ?_
                rintro stFa ⟨hstkFa, hgFa, hmFa⟩; refine ⟨[stAbs.mem.read32 (exprAddr e + 4)], by simp [hstkFa, takeResults], ?_⟩; rw [hgFa, hmFa]
                apply wp_localGet; wasm_norm
                refine wp_call h208 decode_chk_expr_b (by rfl) (chk_expr_field_triple' AAbs heVAbs 8 ⟨rfl, by decide⟩ _ rfl) ?_
                rintro stFb ⟨hstkFb, hgFb, hmFb⟩; refine ⟨[stAbs.mem.read32 (exprAddr e + 8)], by simp [hstkFb, takeResults], ?_⟩; rw [hgFb, hmFb]
                apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hul13]
                apply wp_localGet; wasm_norm
                refine wp_call h210 decode_chk_expr_d (by rfl) (chk_expr_field_triple' AAbs heVAbs 16 ⟨rfl, by decide⟩ _ rfl) ?_
                rintro stFd ⟨hstkFd, hgFd, hmFd⟩; refine ⟨[stAbs.mem.read32 (exprAddr e + 16)], by simp [hstkFd, takeResults], ?_⟩; rw [hgFd, hmFd]
                refine wp_call h73 hdecMk (by rfl) (hTrMk _ rfl) ?_
                rintro stR ⟨res, hres0, hstkR, B3, S3, hMono3, hresV3, hTyp3⟩
                refine ⟨[res], by simp [hstkR, takeResults], ?_⟩
                apply wp_localSet; apply wp_br; wasm_norm
                exact ⟨⟨rfl, by simp [setAt, hul2], by simp [setAt, hul3],
                  Or.inr ⟨by simp [setAt], by simp [setAt, hres0], B3, S3, hMono3, by simp [setAt, hresV3], by simp [setAt, hTyp3]⟩⟩,
                  by change 0 < _; split at humeas; exact absurd (hul7.symm.trans ‹_›) (by decide); omega⟩
              · apply wp_localGet; rw [hul7]; apply wp_i32Eqz
                refine wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32] at h)
                apply wp_nil; apply wp_localGet; rw [hul2]; apply wp_globalSet; apply wp_localGet; apply wp_ret
                have B3' : ArenaBudget ums (setAt ugs 10 (g 10)) l3 e3 dRem :=
                  arenaBudget_of_workStackB_mod B3 rfl (fun k hk => by dsimp [setAt]; rw [beq_false_of_ne hk]; rfl) (fun _ _ => rfl)
                obtain ⟨S3', hMono3'⟩ := completeState_of_workStackB_mod (g' := setAt ugs 10 (g 10)) S3 B3 rfl
                  (fun k hk => by dsimp [setAt]; rw [beq_false_of_ne hk]; rfl) (fun _ _ => rfl)
                obtain ⟨hresV3', hresD3'⟩ := hMono3'.1 (uloc 13) hresV3
                exact ⟨Or.inr trivial, uloc 13, hul13_0, rfl, B3', S3', hMono3.trans hMono3', hresV3', by rw [hresD3']; exact hTyp3⟩
          · -- `isForall = 1` (`ForallE` up-loop): `ensure_sort` + 1-iter `level_is_equiv`/`level_mk_imax` + `expr_mk_sort`!
            apply wp_ifElse_true (by decide)
            dsimp only [BinderUpContract] at hUp; simp only [↓reduceIte] at hUp
            apply wp_localGet; wasm_norm
            refine wp_call h226 VerticalF2.decode_ensure_sort (by rfl) (hUp _ rfl) ?_
            rintro stE ⟨bodyLvl, hstkE, hblNN, hszE, bodyS1, hdecS1, hTrS1⟩
            refine ⟨[bodyLvl], by simp [hstkE, takeResults], ?_⟩
            apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32LtS; wasm_norm
            refine wp_brIf (fun h => by have h0 : toInt32 0 = 0 := rfl; rw [h0] at h; simp [hblNN, boolToU32] at h) (fun _ => ?_)
            apply wp_localGet; apply wp_localSet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl6]
            apply wp_block
            let piUpInv : StatePred := fun su =>
              su.stack = [] ∧ su.locals 2 = g 10 ∧ su.locals 3 = g 10 + 4 ∧
              ((su.globals = stE.globals ∧ su.mem = stE.mem ∧ su.locals 7 = 1 ∧ su.locals 11 = bodyLvl) ∨
               (su.locals 7 = 0 ∧
                WasmTriple allKernelEnv (fun st => st = ⟨initLocals [su.locals 11], su.globals, su.mem, []⟩) exprMkSortInstrs
                  (FuncPost (fun stR => ∃ res : UInt32, res ≠ 0 ∧ stR.stack = [res] ∧
                    ArenaBudget stR.mem stR.globals l3 e3 dRem ∧
                    ∃ S3 : CompleteState stR.mem stR.globals env,
                      ArenaMono S.f3.arena S3.f3.arena ∧ S3.f3.arena.exprValid res ∧
                      Spec.HasType env [] (S.f3.arena.denoteExpr e) (S3.f3.arena.denoteExpr res)))))
            refine wp_loop piUpInv (fun su => if su.locals 7 = 0 then 0 else 1) ?_ ?_
            · exact ⟨rfl, by simp [setAt, hdl2], by simp [setAt, hdl3], Or.inl ⟨rfl, rfl, by simp [setAt], by simp [setAt]⟩⟩
            · intro _ su ⟨⟨hustk, hul2, hul3, hucase⟩, humeas⟩
              rcases su with ⟨uloc, ugs, ums, ustks⟩; dsimp only at hustk hul2 hul3 hucase humeas; cases hustk
              rcases hucase with ⟨hug, hum, hul7, hul11⟩ | ⟨hul7, hTrSort⟩
              · cases hug; cases hum
                apply wp_localGet; rw [hul7]; apply wp_i32Eqz
                refine wp_brIf (fun h => by simp [boolToU32] at h) (fun _ => ?_)
                apply wp_localGet; rw [hul7]; apply wp_i32Const; apply wp_i32Sub; apply wp_localSet
                apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
                wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hul3, h1m1, h0s, UInt32.add_zero]
                apply wp_i32Load0 (by omega); apply wp_localSet
                apply wp_localGet; apply wp_i32Const; wasm_norm
                refine wp_call h30 hdecS1 (by rfl) (hTrS1 _ rfl) ?_
                rintro stS1 ⟨oneLvl, hstkS1, bodyEq, h42, hdecEq, hTrEq⟩
                refine ⟨[oneLvl], by simp [hstkS1, takeResults], ?_⟩
                refine wp_call h42 hdecEq (by rfl) (hTrEq _ rfl) ?_
                rintro stEq ⟨isEq, hstkEq, hEqNe0, hEq0⟩
                refine ⟨[isEq], by simp [hstkEq, takeResults], ?_⟩
                apply wp_i32Eqz
                by_cases hisEq0 : isEq = 0
                · subst hisEq0; apply wp_ifElse_true (by decide)
                  obtain ⟨bodyIm, h35, hdecIm, hTrIm⟩ := hEq0 rfl
                  apply wp_localGet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hul11]
                  refine wp_call h35 hdecIm (by rfl) (hTrIm _ rfl) ?_
                  rintro stIm ⟨resLvl, hstkIm, hTrMkS⟩
                  refine ⟨[resLvl], by simp [hstkIm, takeResults], ?_⟩
                  apply wp_localSet; apply wp_nil; apply wp_br; wasm_norm
                  exact ⟨⟨rfl, by simp [setAt, hul2], by simp [setAt, hul3], Or.inr ⟨by simp [setAt], by simpa [setAt] using hTrMkS⟩⟩,
                    by change 0 < _; split at humeas; exact absurd (hul7.symm.trans ‹_›) (by decide); omega⟩
                · apply wp_ifElse_false (by rw [beq_false_of_ne hisEq0]; rfl); apply wp_nil; apply wp_br; wasm_norm
                  exact ⟨⟨rfl, by simp [setAt, hul2], by simp [setAt, hul3], Or.inr ⟨by simp [setAt], by simpa [setAt, hul11] using hEqNe0 hisEq0⟩⟩,
                    by change 0 < _; split at humeas; exact absurd (hul7.symm.trans ‹_›) (by decide); omega⟩
              · apply wp_localGet; rw [hul7]; apply wp_i32Eqz
                refine wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32] at h)
                apply wp_localGet
                refine wp_call h66 decode_expr_mk_sort (by rfl) (hTrSort _ rfl) ?_
                rintro stR ⟨res, hres0, hstkR, B3, S3, hMono3, hresV3, hTyp3⟩
                refine ⟨[res], by simp [hstkR, takeResults], ?_⟩
                apply wp_localSet; apply wp_nil; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hul2]
                apply wp_globalSet; apply wp_localGet; wasm_norm; apply wp_ret
                have B3' : ArenaBudget stR.mem (setAt stR.globals 10 (g 10)) l3 e3 dRem :=
                  arenaBudget_of_workStackB_mod B3 rfl (fun k hk => by dsimp [setAt]; rw [beq_false_of_ne hk]; rfl) (fun _ _ => rfl)
                obtain ⟨S3', hMono3'⟩ := completeState_of_workStackB_mod (g' := setAt stR.globals 10 (g 10)) S3 B3 rfl
                  (fun k hk => by dsimp [setAt]; rw [beq_false_of_ne hk]; rfl) (fun _ _ => rfl)
                obtain ⟨hresV3', hresD3'⟩ := hMono3'.1 res hresV3
                exact ⟨Or.inr trivial, res, hres0, rfl, B3', S3', hMono3.trans hMono3', hresV3', by rw [hresD3']; exact hTyp3⟩

end Proofs.Completeness
