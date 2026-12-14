import Proofs.Completeness.DefEqHelpersComplete
import Proofs.WhnfDefEqSound.DefEqEtaProofIrrel

/-!
  `Proofs.Completeness.DefEqBindingEtaComplete` — Real-Bytecode `$r2_is_def_eq_binding`
  (`spec_200`, 351 B) & `$r2_def_eq_eta` (`spec_201`, 91 B) Completeness on
  `Generated.All.allKernelEnv` under size-indexed `ArenaBudget` + `ArenaMono` + `CompleteState`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.WhnfDefEqSound

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$r2_is_def_eq_binding` (`spec_200`, 351 B) Completeness on `allKernelEnv`**
    for `Lam` (`tag = 5`) and `ForallE` (`tag = 6`) under `ArenaBudget` + `ArenaMono` + `CompleteState`:
    steps through `r2_lctx_save`, the binder-peeling `loopBody`, `r2BindingTail` (body DefEq via
    `$is_def_eq_types`/`$is_def_eq`), `lctx_pop` loop, `r2_lctx_restore`, and `g 9` restore,
    returning `[1]`. Directly discharges `hBind` in `DefEqStructContract.lam` / `.forallE`. -/
theorem r2_is_def_eq_binding_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env)
    {e1 e2 tag : UInt32}
    (hSave : ∃ bSv : FuncBody, Decode.decodeBody spec_118.rawBytes = some bSv ∧
      ∃ saved : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [], g, m, []⟩) bSv.instrs
        (FuncPost (fun st' => st'.stack = [saved] ∧ st'.globals = g ∧ st'.mem = m ∧
          ∀ loopBody : List Instr,
            (∀ b : FuncBody, Decode.decodeBody rawBody_r2_is_def_eq_binding = some b →
              b = ⟨9, [.globalGet 9, .localSet 3, .globalGet 6, .localSet 4,
                .call FuncId.r2_lctx_save, .localSet 11, .i32Const 0, .localSet 5,
                .i32Const 1, .localSet 10, .block .empty loopBody] ++ r2BindingTail⟩) →
            let loc0 := setAt (setAt (setAt (setAt (setAt (initLocals [e1, e2, tag])
              3 (g 9)) 4 (g 6)) 11 saved) 5 0) 10 1
            WasmWP allKernelEnv [.block .empty loopBody] ⟨loc0, g, m, []⟩
              (fun c stL => c = .normal ∧ stL.stack = [] ∧ stL.locals 2 = tag ∧
                stL.locals 3 = g 9 ∧ stL.locals 4 = g 6 ∧ stL.locals 10 = 1 ∧ stL.locals 11 = saved ∧
                stL.locals 5 = 0 ∧ stL.globals 6 = g 6 ∧
                ((stL.locals 0 = stL.locals 1 ∧
                  ∃ bRs : FuncBody, Decode.decodeBody spec_120.rawBytes = some bRs ∧
                    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [saved], stL.globals, stL.mem, []⟩) bRs.instrs
                      (FuncPost (fun stR => stR.stack = [] ∧
                        ArenaBudget stR.mem (setAt stR.globals 9 (g 9)) lRem eRem dRem ∧
                        ∃ S2 : CompleteState stR.mem (setAt stR.globals 9 (g 9)) env, ArenaMono S.f3.arena S2.f3.arena))) ∨
                 (stL.locals 0 ≠ stL.locals 1 ∧
                  ∃ bBody : FuncBody,
                    Decode.decodeBody (if tag = 6 then spec_204.rawBytes else spec_203.rawBytes) = some bBody ∧
                    WasmTriple allKernelEnv
                      (fun st => st = ⟨initLocals [stL.locals 0, stL.locals 1], stL.globals, stL.mem, []⟩) bBody.instrs
                      (FuncPost (fun stB => stB.stack = [1] ∧ stB.globals 6 = g 6 ∧
                        ∃ bRs : FuncBody, Decode.decodeBody spec_120.rawBytes = some bRs ∧
                          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [saved], stB.globals, stB.mem, []⟩) bRs.instrs
                            (FuncPost (fun stR => stR.stack = [] ∧
                              ArenaBudget stR.mem (setAt stR.globals 9 (g 9)) lRem eRem dRem ∧
                              ∃ S2 : CompleteState stR.mem (setAt stR.globals 9 (g 9)) env, ArenaMono S.f3.arena S2.f3.arena)))))))))) :
    ∃ bB : FuncBody, Decode.decodeBody spec_200.rawBytes = some bB ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e1, e2, tag], g, m, []⟩) bB.instrs
        (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena)) := by
  have h115 : allKernelEnv FuncId.r2_lctx_save = some { numParams := 0, numResults := 1, rawBytes := spec_118.rawBytes } := rfl
  have h116 : allKernelEnv FuncId.r2_lctx_restore = some { numParams := 1, numResults := 0, rawBytes := spec_120.rawBytes } := rfl
  have h203 : allKernelEnv FuncId.is_def_eq = some spec_203 := rfl
  have h204 : allKernelEnv FuncId.is_def_eq_types = some spec_204 := rfl
  have hEx : ∃ b, Decode.decodeBody rawBody_r2_is_def_eq_binding = some b := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hEx; obtain ⟨loopBody, hbEq⟩ := decode_r2_is_def_eq_binding_split hb
  have hDec200 : Decode.decodeBody spec_200.rawBytes = some ⟨9,
      [.globalGet 9, .localSet 3, .globalGet 6, .localSet 4,
       .call FuncId.r2_lctx_save, .localSet 11, .i32Const 0, .localSet 5,
       .i32Const 1, .localSet 10, .block .empty loopBody] ++ r2BindingTail⟩ := by
    rw [← hbEq]; exact hb
  obtain ⟨bSv, hDecSv, saved, hSvTr⟩ := hSave
  refine ⟨_, hDec200, ?_⟩
  rintro _ rfl; unfold FuncPost; simp only [List.cons_append, List.nil_append]
  apply wp_globalGet; apply wp_localSet; apply wp_globalGet; apply wp_localSet
  refine wp_call h115 hDecSv (by rfl) (hSvTr _ rfl) ?_
  rintro stSv ⟨hstkSv, hgSv, hmSv, hLoop⟩; rw [hgSv, hmSv]; refine ⟨[saved], by simp [hstkSv, takeResults], ?_⟩
  apply wp_localSet; apply wp_i32Const; apply wp_localSet; apply wp_i32Const; apply wp_localSet
  have hLoopWP := hLoop loopBody (fun b' hb' => by rw [hb] at hb'; cases hb'; exact hbEq)
  refine wp_seq (is1 := [.block .empty loopBody]) (is2 := r2BindingTail)
    (wp_conseq hLoopWP fun c stL h => ?_)
  rcases h with ⟨rfl, hstkL, hl2, hl3, hl4, hl10, hl11, hl5, hg6L, hTail⟩
  rcases stL with ⟨locL, gL, mL, stkL⟩; dsimp only at hstkL hl2 hl3 hl4 hl10 hl11 hl5 hg6L hTail; subst hstkL
  unfold r2BindingTail
  have hPopRestore : ∀ (locP : Nat → UInt32) (gP : Nat → UInt32) (mP : ByteMem),
      locP 3 = g 9 → locP 4 = g 6 → locP 10 = 1 → locP 11 = saved → gP 6 = g 6 →
      (∃ bRs : FuncBody, Decode.decodeBody spec_120.rawBytes = some bRs ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [saved], gP, mP, []⟩) bRs.instrs
          (FuncPost (fun stR => stR.stack = [] ∧
            ArenaBudget stR.mem (setAt stR.globals 9 (g 9)) lRem eRem dRem ∧
            ∃ S2 : CompleteState stR.mem (setAt stR.globals 9 (g 9)) env, ArenaMono S.f3.arena S2.f3.arena))) →
      WasmWP allKernelEnv
        [.block .empty [.loop .empty [.globalGet 6, .localGet 4, .i32LeU, .brIf 1, .call FuncId.lctx_pop, .br 0]],
         .localGet 11, .call FuncId.r2_lctx_restore, .localGet 3, .globalSet 9, .localGet 10]
        ⟨locP, gP, mP, []⟩
        (fun c st' => (c = .normal ∨ c = .ret) ∧ st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena) := by
    intro locP gP mP hp3 hp4 hp10 hp11 hpg6 ⟨bRs, hDecRs, hRsTr⟩
    apply wp_block; refine wp_loop (fun s => s = ⟨locP, gP, mP, []⟩) (fun _ => 0) rfl ?_
    intro kP; rintro _ ⟨rfl, _⟩; apply wp_globalGet; rw [hpg6]; apply wp_localGet; rw [hp4]; apply wp_i32LeU
    refine wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32] at h)
    apply wp_localGet; rw [hp11]
    refine wp_call h116 hDecRs (by rfl) (hRsTr _ rfl) ?_
    rintro stR ⟨_, B2, S2, hM2⟩; refine ⟨[], by simp [takeResults], ?_⟩
    apply wp_localGet; rw [hp3]; apply wp_globalSet; apply wp_localGet; rw [hp10]; apply wp_nil
    exact ⟨Or.inl rfl, rfl, B2, S2, hM2⟩
  apply wp_localGet; rw [hl10]; apply wp_localGet; apply wp_localGet; apply wp_i32Ne; apply wp_i32And
  rcases hTail with ⟨hEq01, hRs⟩ | ⟨hNe01, bBody, hDecBody, hBodyTr⟩
  · rw [hEq01]; apply wp_ifElse_false (by simp [boolToU32]); apply wp_nil
    exact hPopRestore locL gL mL hl3 hl4 hl10 hl11 hg6L hRs
  · apply wp_ifElse_true (by simp [bne_iff_ne, hNe01, boolToU32])
    apply wp_localGet; rw [hl5]; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; rw [hl2]; apply wp_i32Const; apply wp_i32Eq
    by_cases ht6 : tag = 6
    · subst ht6; simp only [↓reduceIte] at hDecBody
      apply wp_ifElse_true (by decide); apply wp_localGet; apply wp_localGet
      refine wp_call h204 hDecBody (by rfl) (hBodyTr _ rfl) ?_
      rintro stB ⟨hstkB, hg6B, hRs⟩; refine ⟨[1], by simp [hstkB, spec_204, takeResults], ?_⟩; apply wp_localSet; apply wp_nil; apply wp_nil
      exact hPopRestore (setAt locL 10 1) stB.globals stB.mem (by simp [setAt, hl3]) (by simp [setAt, hl4]) (by simp [setAt]) (by simp [setAt, hl11]) hg6B hRs
    · simp only [ht6, ↓reduceIte] at hDecBody
      apply wp_ifElse_false (by simp [beq_false_of_ne ht6, boolToU32]); apply wp_localGet; apply wp_localGet
      refine wp_call h203 hDecBody (by rfl) (hBodyTr _ rfl) ?_
      rintro stB ⟨hstkB, hg6B, hRs⟩; refine ⟨[1], by simp [hstkB, spec_203, takeResults], ?_⟩; apply wp_localSet; apply wp_nil; apply wp_nil
      exact hPopRestore (setAt locL 10 1) stB.globals stB.mem (by simp [setAt, hl3]) (by simp [setAt, hl4]) (by simp [setAt]) (by simp [setAt, hl11]) hg6B hRs

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$r2_def_eq_eta` (`spec_201`, 91 B) Completeness on `allKernelEnv`**
    under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
theorem r2_def_eq_eta_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env)
    {lam other : UInt32} (hlamV : S.f3.arena.exprValid lam)
    (hStep : ∃ bSv : FuncBody, Decode.decodeBody spec_118.rawBytes = some bSv ∧
      ∃ saved : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [], g, m, []⟩) bSv.instrs
        (FuncPost (fun stSv => stSv.stack = [saved] ∧ stSv.globals = g ∧ stSv.mem = m ∧
          ∃ bPush : FuncBody, Decode.decodeBody spec_119.rawBytes = some bPush ∧
            ∃ fid : UInt32, fid ≠ 0 ∧
              WasmTriple allKernelEnv
                (fun st => st = ⟨initLocals [m.read32 (exprAddr lam + 4), m.read32 (exprAddr lam + 8), 0, m.read32 (exprAddr lam + 16)], g, m, []⟩)
                bPush.instrs
                (FuncPost (fun stP => stP.stack = [fid] ∧
                  ∃ bFv : FuncBody, Decode.decodeBody spec_65.rawBytes = some bFv ∧
                    ∃ fv : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [fid], stP.globals, stP.mem, []⟩) bFv.instrs
                      (FuncPost (fun stF => stF.stack = [fv] ∧
                        ∃ bC : FuncBody, Decode.decodeBody spec_126.rawBytes = some bC ∧
                          ∃ bd : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [lam], stF.globals, stF.mem, []⟩) bC.instrs
                            (FuncPost (fun stC => stC.stack = [bd] ∧
                              ∃ bInst : FuncBody, Decode.decodeBody spec_86.rawBytes = some bInst ∧
                                ∃ lhs : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [bd, fv], stC.globals, stC.mem, []⟩) bInst.instrs
                                  (FuncPost (fun stI => stI.stack = [lhs] ∧
                                    ∃ bApp : FuncBody, Decode.decodeBody spec_70.rawBytes = some bApp ∧
                                      ∃ rhs : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [other, fv], stI.globals, stI.mem, []⟩) bApp.instrs
                                        (FuncPost (fun stA => stA.stack = [rhs] ∧
                                          ∃ bDeq : FuncBody, Decode.decodeBody spec_203.rawBytes = some bDeq ∧
                                            WasmTriple allKernelEnv (fun st => st = ⟨initLocals [lhs, rhs], stA.globals, stA.mem, []⟩) bDeq.instrs
                                              (FuncPost (fun stD => stD.stack = [1] ∧
                                                ∃ bPop : FuncBody, Decode.decodeBody spec_17.rawBytes = some bPop ∧
                                                  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [], stD.globals, stD.mem, []⟩) bPop.instrs
                                                    (FuncPost (fun stPop => stPop.stack = [] ∧
                                                      ∃ bRs : FuncBody, Decode.decodeBody spec_120.rawBytes = some bRs ∧
                                                        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [saved], stPop.globals, stPop.mem, []⟩) bRs.instrs
                                                          (FuncPost (fun stR => stR.stack = [] ∧
                                                            ArenaBudget stR.mem stR.globals lRem eRem dRem ∧
                                                            ∃ S2 : CompleteState stR.mem stR.globals env, ArenaMono S.f3.arena S2.f3.arena))))))))))))))))))) :
    ∃ bEta : FuncBody, Decode.decodeBody spec_201.rawBytes = some bEta ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [lam, other], g, m, []⟩) bEta.instrs
        (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena)) := by
  have h17 : allKernelEnv FuncId.lctx_pop = some { numParams := 0, numResults := 0, rawBytes := spec_17.rawBytes } := rfl
  have h65 : allKernelEnv FuncId.expr_mk_fvar = some { numParams := 1, numResults := 1, rawBytes := spec_65.rawBytes } := rfl
  have h70 : allKernelEnv FuncId.expr_mk_app = some { numParams := 2, numResults := 1, rawBytes := spec_70.rawBytes } := rfl
  have h86 : allKernelEnv FuncId.expr_instantiate1 = some { numParams := 2, numResults := 1, rawBytes := spec_86.rawBytes } := rfl
  have h111 : allKernelEnv FuncId.r2_lctx_push = some { numParams := 4, numResults := 1, rawBytes := spec_119.rawBytes } := rfl
  have h115 : allKernelEnv FuncId.r2_lctx_save = some { numParams := 0, numResults := 1, rawBytes := spec_118.rawBytes } := rfl
  have h116 : allKernelEnv FuncId.r2_lctx_restore = some { numParams := 1, numResults := 0, rawBytes := spec_120.rawBytes } := rfl
  have h124 : allKernelEnv FuncId.r2_expr_a = some spec_124 := rfl
  have h125 : allKernelEnv FuncId.r2_expr_b = some spec_125 := rfl
  have h126 : allKernelEnv FuncId.r2_expr_c = some spec_126 := rfl
  have h127 : allKernelEnv FuncId.r2_expr_d = some spec_127 := rfl
  have h203 : allKernelEnv FuncId.is_def_eq = some spec_203 := rfl
  have hDec124 : Decode.decodeBody spec_124.rawBytes = some ⟨0, [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  have hDec127 : Decode.decodeBody spec_127.rawBytes = some ⟨0, [.i32Const 0x06800010, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  obtain ⟨bSv, hDecSv, saved, hSvTr⟩ := hStep
  refine ⟨⟨4, r2DefEqEtaInstrs⟩, decode_r2_def_eq_eta, ?_⟩
  rintro _ rfl; unfold r2DefEqEtaInstrs FuncPost
  refine wp_call h115 hDecSv (by rfl) (hSvTr _ rfl) ?_
  rintro stSv ⟨hstkSv, hgSv, hmSv, bPush, hDecP, fid, hfid0, hPushTr⟩; rw [hgSv, hmSv]
  refine ⟨[saved], by simp [hstkSv, takeResults], ?_⟩; apply wp_localSet
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
  refine wp_call h124 hDec124 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 4) rfl (by decide) hlamV _ rfl) ?_
  rintro stA ⟨hstkA, hgA, hmA⟩; rw [hgA, hmA]; refine ⟨[m.read32 (exprAddr lam + 4)], by simp [hstkA, spec_124, takeResults], ?_⟩
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
  refine wp_call h125 decode_r2_expr_b (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 8) rfl (by decide) hlamV _ rfl) ?_
  rintro stB ⟨hstkB, hgB, hmB⟩; rw [hgB, hmB]; refine ⟨[m.read32 (exprAddr lam + 8)], by simp [hstkB, spec_125, takeResults], ?_⟩
  apply wp_i32Const; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
  refine wp_call h127 hDec127 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 16) rfl (by decide) hlamV _ rfl) ?_
  rintro stD0 ⟨hstkD0, hgD0, hmD0⟩; rw [hgD0, hmD0]; refine ⟨[m.read32 (exprAddr lam + 16)], by simp [hstkD0, spec_127, takeResults], ?_⟩
  refine wp_call h111 hDecP (by rfl) (hPushTr _ rfl) ?_
  rintro stP ⟨hstkP, bFv, hDecFv, fv, hFvTr⟩; refine ⟨[fid], by simp [hstkP, takeResults], ?_⟩
  apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
  apply wp_ifElse_false (by simp [beq_false_of_ne hfid0, boolToU32]); apply wp_nil
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  refine wp_call h65 hDecFv (by rfl) (hFvTr _ rfl) ?_
  rintro stF ⟨hstkF, bC, hDecC, bd, hCTr⟩; refine ⟨[fv], by simp [hstkF, takeResults], ?_⟩; apply wp_localSet
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
  refine wp_call h126 hDecC (by rfl) (hCTr _ rfl) ?_
  rintro stC ⟨hstkC, bInst, hDecI, lhs, hInstTr⟩; refine ⟨[bd], by simp [hstkC, spec_126, takeResults], ?_⟩
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  refine wp_call h86 hDecI (by rfl) (hInstTr _ rfl) ?_
  rintro stI ⟨hstkI, bApp, hDecA, rhs, hAppTr⟩; refine ⟨[lhs], by simp [hstkI, takeResults], ?_⟩
  apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  refine wp_call h70 hDecA (by rfl) (hAppTr _ rfl) ?_
  rintro stA ⟨hstkA, bDeq, hDecD, hDeqTr⟩; refine ⟨[rhs], by simp [hstkA, takeResults], ?_⟩
  refine wp_call h203 hDecD (by rfl) (hDeqTr _ rfl) ?_
  rintro stD ⟨hstkD, bPop, hDecPop, hPopTr⟩; refine ⟨[1], by simp [hstkD, spec_203, takeResults], ?_⟩; apply wp_localSet
  refine wp_call h17 hDecPop (by rfl) (hPopTr _ rfl) ?_
  rintro stPop ⟨_, bRs, hDecRs, hRsTr⟩; refine ⟨[], by simp [takeResults], ?_⟩
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call h116 hDecRs (by rfl) (hRsTr _ rfl) ?_
  rintro stR ⟨_, B2, S2, hM2⟩; refine ⟨[], by simp [takeResults], ?_⟩
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_nil
  exact ⟨Or.inl rfl, rfl, B2, S2, hM2⟩

end Proofs.Completeness
