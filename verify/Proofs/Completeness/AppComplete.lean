import Proofs.Completeness.WorkStackB
import Proofs.InferAppBinder.InferApp

/-!
  `Proofs.Completeness.AppComplete` — Real-Bytecode `$chk_infer_app` (`spec_234`,
  `Proofs.InferAppBinder.chkInferAppInstrs`, 847 bytes) Body Completeness on
  `Generated.All.allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`.

  Discharges the full real-bytecode body of `$chk_infer_app` for `App fn arg` (`tag = 4`,
  non-`App` `fn`, non-`App`/non-`Lam` `arg`, empty top-level `lctx`, `g 41 = 0`), covering:
  - `$enter_root` outer loop & spine-collection loop + Work Stack B argument store,
  - `$infer_type(fn)` -> `fnTy`,
  - `$arg_loop` both when `fnTy` is already a syntactic `ForallE` (`tag = 6`) and when
    `fnTy` requires `$whnf(fnTy)` -> `piTy` (`tag = 6`),
  - `$infer_type(arg)` -> `argTy` & `$chk_app_check_dom(argTy, domE, sp0, 0, 0)`,
  - `$r2_inst_rev_closed(bodyE, sp0, 1, 0)` -> `resTy`, `g 10 := sp0`, `$chk_infer_cache_put`,
    and non-zero return `resTy` with `Spec.HasType env [] (.app fn arg) (denoteExpr resTy)`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.InferAppBinder

/-- Recursive callee completeness bundle for `$chk_infer_app` (`spec_234`) on `allKernelEnv`
    under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
def AppBodyContract {m g env} {l2 e2 l3 e3 dRem : Nat}
    (S : CompleteState m g env) (e : UInt32) (fnV argV : VExpr) : Prop :=
  let fnE := m.read32 (exprAddr e + 4)
  let argE := m.read32 (exprAddr e + 8)
  ∀ (mW : ByteMem), mW.sizeBytes = m.sizeBytes →
    (∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → mW.read8 x = m.read8 x) →
    mW.read32 (g 10) = argE →
    let gW := setAt g 10 (g 10 + 4)
    ∃ bodyI : FuncBody, Decode.decodeBody rawBody_infer_type = some bodyI ∧
    -- (1) `$infer_type(fnE)` -> `fnTy ≠ 0`
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [fnE], gW, mW, []⟩) bodyI.instrs
      (FuncPost (fun st1 => ∃ fnTy : UInt32, fnTy ≠ 0 ∧ st1.stack = [fnTy] ∧
        ∃ A1 : ArenaValid st1.mem st1.globals env [], ArenaMono S.f3.arena A1 ∧ A1.exprValid fnTy ∧
        -- (2) If `tag(fnTy) ≠ 6`, `$whnf(fnTy)` -> `piTy` with `tag(piTy) = 6`; else `piTy = fnTy`
        (∀ (piTy : UInt32) (mP : ByteMem) (gP : Nat → UInt32) (AP : ArenaValid mP gP env []),
          ArenaMono A1 AP → AP.exprValid piTy → mP.read32 (exprAddr piTy) = 6 →
          gP 41 = 0 → mP.read32 (g 10) = argE →
          let domE := mP.read32 (exprAddr piTy + 8)
          let bodyE := mP.read32 (exprAddr piTy + 12)
          -- (3) `$infer_type(argE)` -> `argTy ≠ 0`
          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [argE], gP, mP, []⟩) bodyI.instrs
            (FuncPost (fun st2 => ∃ argTy : UInt32, argTy ≠ 0 ∧ st2.stack = [argTy] ∧
              -- (4) `$chk_app_check_dom(argTy, domE, sp0, 0, 0)` -> `ok ≠ 0`
              ∃ bodyDom : FuncBody, allKernelEnv FuncId.chk_app_check_dom = some { numParams := 5, numResults := 1, rawBytes := spec_233.rawBytes } ∧
              Decode.decodeBody spec_233.rawBytes = some bodyDom ∧
              WasmTriple allKernelEnv (fun st => st = ⟨initLocals [argTy, domE, g 10, 0, 0], st2.globals, st2.mem, []⟩) bodyDom.instrs
                (FuncPost (fun st3 => ∃ ok : UInt32, ok ≠ 0 ∧ st3.stack = [ok] ∧
                  ∃ A3 : ArenaValid st3.mem st3.globals env [], ArenaMono AP A3 ∧
                  st3.mem.read32 (exprAddr piTy + 12) = bodyE ∧
                  -- (5) `$r2_inst_rev_closed(bodyE, sp0, 1, 0)` -> `resTy ≠ 0`
                  ∃ bodyInst : FuncBody, allKernelEnv FuncId.r2_inst_rev_closed = some { numParams := 4, numResults := 1, rawBytes := spec_132.rawBytes } ∧
                  Decode.decodeBody spec_132.rawBytes = some bodyInst ∧
                  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [bodyE, g 10, 1, 0], st3.globals, st3.mem, []⟩) bodyInst.instrs
                    (FuncPost (fun st4 => ∃ resTy : UInt32, resTy ≠ 0 ∧ st4.stack = [resTy] ∧
                      ArenaBudget st4.mem st4.globals l2 e2 dRem ∧
                      ∃ S2 : CompleteState st4.mem st4.globals env,
                        ArenaMono S.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid resTy ∧
                        Spec.HasType env [] (.app fnV argV) (S2.f3.arena.denoteExpr resTy) ∧
                        -- (6) `$chk_infer_cache_put(e, 0, resTy)` (discharged in `AuditDischarge` via `chk_infer_cache_put_triple`)
                        WasmTriple allKernelEnv
                          (fun st => st = ⟨initLocals [e, 0, resTy], setAt st4.globals 10 (g 10), st4.mem, []⟩)
                          chkInferCachePutInstrs
                          (FuncPost (fun st5 => st5.stack = [] ∧ st5.globals = setAt st4.globals 10 (g 10) ∧
                            ArenaBudget st5.mem st5.globals l3 e3 dRem ∧
                            ∃ S3 : CompleteState st5.mem st5.globals env,
                              ArenaMono S2.f3.arena S3.f3.arena))))))))) ∧
        (st1.mem.read32 (exprAddr fnTy) = 6 → st1.globals 41 = 0 ∧ st1.mem.read32 (g 10) = argE) ∧
        (st1.mem.read32 (exprAddr fnTy) ≠ 6 →
          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [fnTy], st1.globals, st1.mem, []⟩) whnfInstrs
            (FuncPost (fun stW => ∃ piTy : UInt32, stW.stack = [piTy] ∧
              ∃ AW : ArenaValid stW.mem stW.globals env [], ArenaMono A1 AW ∧ AW.exprValid piTy ∧
                stW.mem.read32 (exprAddr piTy) = 6 ∧ stW.globals 41 = 0 ∧ stW.mem.read32 (g 10) = argE)))))

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$chk_infer_app` (`spec_234`, `chkInferAppInstrs`) Body Completeness**
    on `allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
theorem chk_infer_app_body_complete_allKernelEnv
    {m g env l1 e1 l2 e2 l3 e3 dRem} (S : CompleteState m g env) (B : ArenaBudget m g l1 e1 dRem)
    {e : UInt32} {fnV argV : VExpr}
    (heV : S.f3.arena.exprValid e) (heD : S.f3.arena.denoteExpr e = .app fnV argV)
    (hFnNotApp : m.read32 (exprAddr (m.read32 (exprAddr e + 4))) ≠ 4)
    (hArgNotApp : m.read32 (exprAddr (m.read32 (exprAddr e + 8))) ≠ 4)
    (hArgNotLam : m.read32 (exprAddr (m.read32 (exprAddr e + 8))) ≠ 5)
    (hSpLo : 0x3B000000 ≤ (g 10).toNat) (hSpHi : (g 10).toNat < 1006632944)
    (hContract : AppBodyContract (l2 := l2) (e2 := e2) (l3 := l3) (e3 := e3) (dRem := dRem) S e fnV argV) :
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      chkInferAppInstrs
      (FuncPost (fun st' =>
        ∃ ty : UInt32, ty ≠ 0 ∧ st'.stack = [ty] ∧
          ArenaBudget st'.mem st'.globals l3 e3 dRem ∧
          ∃ S' : CompleteState st'.mem st'.globals env,
            ArenaMono S.f3.arena S'.f3.arena ∧ S'.f3.arena.exprValid ty ∧
            Spec.HasType env [] (.app fnV argV) (S'.f3.arena.denoteExpr ty))) := by
  have h117 : allKernelEnv FuncId.r2_ctx_get = some { numParams := 0, numResults := 1, rawBytes := rawBody_r2_ctx_get } := subVertical_allKernelEnv.get (by decide) rfl
  have h121 : allKernelEnv FuncId.r2_ctx_for = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_ctx_for } := subVertical_allKernelEnv.get (by decide) rfl
  have h185 : allKernelEnv FuncId.whnf = some { numParams := 1, numResults := 1, rawBytes := rawBody_whnf } := subVertical_allKernelEnv.get (by decide) rfl
  have h206 : allKernelEnv FuncId.chk_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := subVertical_allKernelEnv.get (by decide) rfl
  have h207 : allKernelEnv FuncId.chk_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a } := subVertical_allKernelEnv.get (by decide) rfl
  have h208 : allKernelEnv FuncId.chk_expr_b = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_b } := subVertical_allKernelEnv.get (by decide) rfl
  have h209 : allKernelEnv FuncId.chk_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_c } := subVertical_allKernelEnv.get (by decide) rfl
  have h231 : allKernelEnv FuncId.chk_infer_cache_put = some { numParams := 3, numResults := 0, rawBytes := rawBody_chk_infer_cache_put } := subVertical_allKernelEnv.get (by decide) rfl
  have h244 : allKernelEnv FuncId.infer_type = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := subVertical_allKernelEnv.get (by decide) rfl
  have hspec := S.f3.arena.expr_node_spec e heV; rw [heD] at hspec
  obtain ⟨htag, hfnV, _, hargV, _⟩ := hspec
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hsz := S.f3.arena.mem_size
  have hCtxGet0 : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [], g, m, []⟩) ctxGetInstrs
      (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m)) := by
    rintro _ rfl; unfold ctxGetInstrs FuncPost; apply wp_globalGet; rw [B.lctxEmpty]; apply wp_i32Eqz
    apply wp_ifElse_true (by decide); apply wp_i32Const; apply wp_ret; exact ⟨Or.inr rfl, rfl, rfl, rfl⟩
  rintro _ rfl; unfold chkInferAppInstrs FuncPost
  apply wp_globalGet; apply wp_localSet; apply wp_globalGet; apply wp_localSet
  -- Outer `$enter_root` loop: single pass returning via `.ret`!
  let outerInv : StatePred := fun s => s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧ s.locals 0 = e ∧ s.locals 1 = g 10
  refine wp_loop outerInv (fun _ => 0) ⟨rfl, rfl, rfl, by simp [setAt, initLocals], by simp [setAt]⟩ ?_
  intro _ s ⟨⟨hgs, hms', hstks, hl0, hl1⟩, _⟩
  rcases s with ⟨loc, gs, ms, stks⟩; dsimp only at hgs hms' hstks hl0 hl1; cases hgs; cases hms'; cases hstks
  apply wp_globalGet; apply wp_localSet; apply wp_localGet; apply wp_localSet
  apply wp_i32Const; apply wp_localSet; apply wp_i32Const; apply wp_localSet
  refine wp_call h117 decode_r2_ctx_get (by rfl) (hCtxGet0 _ rfl) ?_
  rintro stG ⟨hstkG, hgG, hmG⟩; refine ⟨[0], by simp [hstkG, takeResults], ?_⟩; rw [hgG, hmG]
  apply wp_localSet
  -- Spine loop (1 iteration: collects `argE` at `g 10`, advances `g 10 := g 10 + 4`, sets `loc 3 := fnE`, `loc 4 := 1`)
  apply wp_block
  let spineInv : StatePred := fun s =>
    s.stack = [] ∧ s.locals 0 = e ∧ s.locals 1 = g 10 ∧ s.locals 2 = g 10 ∧ s.locals 10 = 0 ∧
    ((s.globals = g ∧ s.mem = m ∧ s.locals 3 = e ∧ s.locals 4 = 0) ∨
     (s.globals = setAt g 10 (g 10 + 4) ∧ s.locals 3 = m.read32 (exprAddr e + 4) ∧ s.locals 4 = 1 ∧
      s.mem.sizeBytes = m.sizeBytes ∧
      (∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → s.mem.read8 x = m.read8 x) ∧
      s.mem.read32 (g 10) = m.read32 (exprAddr e + 8)))
  refine wp_loop spineInv (fun s => if s.locals 4 = 0 then 1 else 0) ?_ ?_
  · exact ⟨rfl, by simp [setAt, hl0], by simp [setAt, hl1], by simp [setAt], by simp [setAt],
      Or.inl ⟨rfl, rfl, by simp [setAt, hl0], by simp [setAt]⟩⟩
  · intro _ sp ⟨⟨hspStk, hsp0, hsp1, hsp2, hsp10, hspCase⟩, hspMeas⟩
    rcases sp with ⟨sloc, sgs, sms, sstks⟩; dsimp only at hspStk hsp0 hsp1 hsp2 hsp10 hspCase hspMeas; cases hspStk
    rcases hspCase with ⟨hsg, hsm, hsl3, hsl4⟩ | ⟨hsg, hsl3, hsl4, hszW, hmemW, hargW⟩
    · cases hsg; cases hsm
      apply wp_localGet; rw [hsl3]
      refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' S.f3.arena heV 0 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stT ⟨hstkT, hgT, hmT⟩; rw [show m.read32 (exprAddr e + 0) = 4 by simpa using htag] at hstkT
      refine ⟨[4], by simp [hstkT, takeResults], ?_⟩; rw [hgT, hmT]
      apply wp_i32Const; apply wp_i32Ne
      refine wp_brIf (fun h => by simp [boolToU32] at h) (fun _ => ?_)
      apply wp_localGet; apply wp_localGet; rw [hsl3, hsp0]; apply wp_i32Ne
      apply wp_ifElse_false (by simp [boolToU32]); apply wp_nil
      apply wp_globalGet; apply wp_i32Const; apply wp_i32GeU
      have hnotGe : ¬(1006632944 ≤ g 10) := by rw [UInt32.le_iff_toNat_le]; have : (1006632944 : UInt32).toNat = 1006632944 := rfl; omega
      apply wp_ifElse_false (by rw [decide_eq_false hnotGe]; decide); apply wp_nil
      apply wp_globalGet; apply wp_localGet; rw [hsl3]
      refine wp_call h208 decode_chk_expr_b (by rfl) (chk_expr_field_triple' S.f3.arena heV 8 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stB ⟨hstkB, hgB, hmB⟩; refine ⟨[m.read32 (exprAddr e + 8)], by simp [hstkB, takeResults], ?_⟩; rw [hgB, hmB]
      apply wp_i32Store0 (by omega); intro mW hmW
      have hszW' := ByteMem.store32_sizeBytes hmW
      have hmemW' : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → mW.read8 x = m.read8 x := fun x hx =>
        ByteMem.read8_store32_disjoint hmW (by omega) (by omega)
      have hargW' : mW.read32 (g 10) = m.read32 (exprAddr e + 8) := read32_store32_self' hmW (by omega)
      apply wp_globalGet; apply wp_i32Const; apply wp_i32Add; apply wp_globalSet
      apply wp_localGet; rw [hsl4]; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
      apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hsl3]
      obtain ⟨S_W, hMonoW⟩ := completeState_of_workStackB_mod (g' := setAt g 10 (g 10 + 4)) S B hszW'
        (fun k hk => by dsimp [setAt]; rw [beq_false_of_ne hk]; rfl) hmemW'
      have heVW : S_W.f3.arena.exprValid e := (hMonoW.1 e heV).1
      have hfnW : mW.read32 (exprAddr e + 4) = m.read32 (exprAddr e + 4) := by
        have hlt := S.f3.arena.expr_valid_lt e heV; have hea := exprAddr_toNat e hlt; have hmax : exprMaxEntries = 20971519 := rfl
        have h4n : (4 : UInt32).toNat = 4 := rfl
        have hagLo : memAgreeOn m mW 0x2C 0x3B000000 := fun x _ h2 => (hmemW' x (Or.inl h2)).symm
        exact (read32_eq_of_memAgreeOn hagLo (c := exprAddr e + 4)
          (by rw [UInt32.toNat_add, hea, h4n, Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [UInt32.toNat_add, hea, h4n, Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [UInt32.toNat_add, hea, h4n, Nat.mod_eq_of_lt (by omega)]; omega)).symm
      refine wp_call h207 decode_chk_expr_a (by rfl) (chk_expr_field_triple' S_W.f3.arena heVW 4 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stA ⟨hstkA, hgA, hmA⟩; rw [hfnW] at hstkA; refine ⟨[m.read32 (exprAddr e + 4)], by simp [hstkA, takeResults], ?_⟩; rw [hgA, hmA]
      apply wp_localSet; apply wp_br; wasm_norm
      exact ⟨⟨rfl, by simp [setAt, hsp0], by simp [setAt, hsp1], by simp [setAt, hsp2], by simp [setAt, hsp10],
        Or.inr ⟨rfl, by simp [setAt], by simp [setAt], hszW', hmemW', hargW'⟩⟩, by simp [hsl4] at hspMeas ⊢; omega⟩
    · -- Spine loop exit: `fnE` has tag ≠ 4!
      cases hsg
      obtain ⟨S_W, hMonoW⟩ := completeState_of_workStackB_mod (g' := setAt g 10 (g 10 + 4)) S B hszW
        (fun k hk => by dsimp [setAt]; rw [beq_false_of_ne hk]; rfl) hmemW
      have hfnVW : S_W.f3.arena.exprValid (m.read32 (exprAddr e + 4)) := (hMonoW.1 _ hfnV).1
      have hfnTagW : sms.read32 (exprAddr (m.read32 (exprAddr e + 4)) + 0) ≠ 4 := by
        have hlt := S.f3.arena.expr_valid_lt _ hfnV; have hea := exprAddr_toNat _ hlt; have hmax : exprMaxEntries = 20971519 := rfl
        have hagLo : memAgreeOn m sms 0x2C 0x3B000000 := fun x _ h2 => (hmemW x (Or.inl h2)).symm
        have heq := (read32_eq_of_memAgreeOn hagLo (c := exprAddr (m.read32 (exprAddr e + 4))) (by omega) (by omega) (by omega)).symm
        simpa [heq] using hFnNotApp
      apply wp_localGet; rw [hsl3]
      refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' S_W.f3.arena hfnVW 0 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stT ⟨hstkT, hgT, hmT⟩
      refine ⟨[sms.read32 (exprAddr (m.read32 (exprAddr e + 4)) + 0)], by simp [hstkT, takeResults], ?_⟩; rw [hgT, hmT]
      apply wp_i32Const; apply wp_i32Ne
      refine wp_brIf (fun _ => ?_) (fun h => by
        have hbt : (sms.read32 (exprAddr (m.read32 (exprAddr e + 4)) + 0) != 4) = true := by rw [bne_iff_ne]; exact hfnTagW
        rw [hbt] at h; simp [boolToU32] at h)
      -- Exited spine loop with `loc 4 = 1`, `loc 3 = fnE`, `loc 10 = 0`!
      apply wp_localGet; rw [hsl4]; apply wp_i32Const; apply wp_i32GtU
      apply wp_ifElse_false (by decide); apply wp_nil
      apply wp_localGet; rw [hsp10]; apply wp_i32Eqz
      apply wp_ifElse_true (by decide)
      obtain ⟨bodyI, hdecI, hTrFn⟩ := hContract sms hszW hmemW hargW
      apply wp_localGet; rw [hsl3]
      refine wp_call h244 hdecI (by rfl) (hTrFn _ rfl) ?_
      rintro st1 ⟨fnTy, hfnTy0, hstk1, A1, hMono1, hfnTyV1, hAfterPi, hTag6, hTagNe6⟩
      refine ⟨[fnTy], by simp [hstk1, takeResults], ?_⟩
      apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; wasm_norm
      apply wp_ifElse_false (by rw [beq_false_of_ne hfnTy0]; rfl); apply wp_nil
      apply wp_globalGet; apply wp_localSet; apply wp_nil
      apply wp_i32Const; apply wp_localSet; apply wp_i32Const; apply wp_localSet
      -- Inner `$arg_loop` (2 iterations: `i = 0 < 1` checks arg & domain; `i = 1 ≥ 1` instantiates, caches, returns!)
      let argInv : StatePred := fun stA =>
        stA.stack = [] ∧ stA.locals 0 = e ∧ stA.locals 1 = g 10 ∧ stA.locals 2 = g 10 ∧
        stA.locals 4 = 1 ∧ stA.locals 6 = 0 ∧
        ((stA.globals = st1.globals ∧ stA.mem = st1.mem ∧ stA.locals 5 = 0 ∧ stA.locals 10 = fnTy) ∨
         (stA.locals 5 = 1 ∧
          ∃ bodyInst : FuncBody, allKernelEnv FuncId.r2_inst_rev_closed = some { numParams := 4, numResults := 1, rawBytes := spec_132.rawBytes } ∧
          Decode.decodeBody spec_132.rawBytes = some bodyInst ∧
          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [stA.locals 10, g 10, 1, 0], stA.globals, stA.mem, []⟩) bodyInst.instrs
            (FuncPost (fun st4 => ∃ resTy : UInt32, resTy ≠ 0 ∧ st4.stack = [resTy] ∧
              ArenaBudget st4.mem st4.globals l2 e2 dRem ∧
              ∃ S2 : CompleteState st4.mem st4.globals env,
                ArenaMono S.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid resTy ∧
                Spec.HasType env [] (.app fnV argV) (S2.f3.arena.denoteExpr resTy) ∧
                WasmTriple allKernelEnv
                  (fun st => st = ⟨initLocals [e, 0, resTy], setAt st4.globals 10 (g 10), st4.mem, []⟩)
                  chkInferCachePutInstrs
                  (FuncPost (fun st5 => st5.stack = [] ∧ st5.globals = setAt st4.globals 10 (g 10) ∧
                    ArenaBudget st5.mem st5.globals l3 e3 dRem ∧
                    ∃ S3 : CompleteState st5.mem st5.globals env,
                      ArenaMono S2.f3.arena S3.f3.arena))))))
      refine wp_loop argInv (fun stA => if stA.locals 5 = 0 then 1 else 0) ?_ ?_
      · exact ⟨rfl, by simp [setAt, hsp0], by simp [setAt, hsp1], by simp [setAt, hsp2], by simp [setAt, hsl4], by simp [setAt],
          Or.inl ⟨rfl, rfl, by simp [setAt], by simp [setAt]⟩⟩
      · intro _ sa ⟨⟨hastk, hal0, hal1, hal2, hal4, hal6, haCase⟩, haMeas⟩
        rcases sa with ⟨aloc, ags, ams, astks⟩; dsimp only at hastk hal0 hal1 hal2 hal4 hal6 haCase haMeas; cases hastk
        unfold chkInferAppArgLoopBody
        rcases haCase with ⟨hag, ham, hal5, hal10⟩ | ⟨hal5, bodyInst, h132, hdecInst, hTrInst⟩
        · -- Iteration 1 (`i = 0 < 1`): ensure `ForallE` (via `whnf` if needed), infer arg, check dom!
          cases hag; cases ham
          apply wp_localGet; apply wp_localGet; apply wp_i32GeU; rw [hal5, hal4]
          apply wp_ifElse_false (by decide); apply wp_nil
          -- Check if `tag(fnTy) ≠ 6`: branch on whether `whnf` is needed!
          apply wp_localGet; rw [hal10]
          refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' A1 hfnTyV1 0 ⟨rfl, by decide⟩ _ rfl) ?_
          rintro stT1 ⟨hstkT1, hgT1, hmT1⟩
          refine ⟨[st1.mem.read32 (exprAddr fnTy + 0)], by simp [hstkT1, takeResults], ?_⟩; rw [hgT1, hmT1]
          apply wp_i32Const; apply wp_i32Ne
          -- Factor the post-Pi-type continuation cleanly for both `tag = 6` and `tag ≠ 6`!
          let afterPi := fun (piTy : UInt32) (mP : ByteMem) (gP : Nat → UInt32) (AP : ArenaValid mP gP env [])
              (hMonoP : ArenaMono A1 AP) (hpiV : AP.exprValid piTy) (hpiTag : mP.read32 (exprAddr piTy) = 6)
              (hgP41 : gP 41 = 0) (hargP : mP.read32 (g 10) = m.read32 (exprAddr e + 8)) (locP : Nat → UInt32)
              (hp0 : locP 0 = e) (hp1 : locP 1 = g 10) (hp2 : locP 2 = g 10) (hp4 : locP 4 = 1)
              (hp5 : locP 5 = 0) (hp6 : locP 6 = 0) (hp10 : locP 10 = piTy) =>
            WasmWP allKernelEnv
              [.globalGet 41,
               .ifElse .empty [.localGet 10, .call FuncId.chk_expr_c, .localSet 10, .localGet 5, .i32Const 1, .i32Add, .localSet 5, .br 1] [],
               .localGet 10, .call FuncId.chk_expr_b, .localSet 11,
               .localGet 2, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 12,
               .localGet 12, .call FuncId.chk_expr_tag, .i32Const 4, .i32Eq,
               .ifElse .empty
                 [.localGet 12, .call FuncId.chk_infer_cache_lookup, .localSet 13,
                  .localGet 13, .i32Eqz,
                  .ifElse .empty
                    [.globalGet 10, .localSet 17,
                     .localGet 17, .i32Const 28, .i32Add, .i32Const 1006632944, .i32GtU,
                     .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 13, .localGet 12, .i32Const 0, .call FuncId.set_error, .i32Const 0, .ret] [],
                     .localGet 17, .localGet 0, .i32Store 2 0, .localGet 17, .localGet 2, .i32Store 2 4,
                     .localGet 17, .localGet 4, .i32Store 2 8, .localGet 17, .localGet 5, .i32Store 2 12,
                     .localGet 17, .localGet 6, .i32Store 2 16, .localGet 17, .localGet 10, .i32Store 2 20,
                     .localGet 17, .localGet 11, .i32Store 2 24, .localGet 17, .i32Const 28, .i32Add, .globalSet 10,
                     .localGet 12, .localSet 0, .br 3] []]
                 [.localGet 12, .call FuncId.chk_expr_tag, .i32Const 5, .i32Eq,
                  .localGet 11, .call FuncId.chk_expr_tag, .i32Const 6, .i32Eq, .i32And,
                  .ifElse .empty
                    [.localGet 12, .call FuncId.chk_infer_cache_lookup, .localSet 13,
                     .localGet 13, .i32Eqz,
                     .ifElse .empty
                       [.localGet 5, .localGet 6, .i32GtU, .localGet 11, .call FuncId.chk_expr_loose_bvar, .i32Const 0, .i32GtU, .i32And,
                        .ifElse .empty [.localGet 11, .localGet 2, .localGet 6, .i32Const 2, .i32Shl, .i32Add, .localGet 5, .localGet 6, .i32Sub, .i32Const 0, .call FuncId.r2_inst_rev_closed, .localSet 11] [],
                        .localGet 12, .localGet 11, .call FuncId.chk_check_type, .i32Eqz,
                        .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
                        .globalGet 11, .localSet 15, .localGet 10, .call FuncId.chk_expr_c, .localSet 10,
                        .localGet 5, .i32Const 1, .i32Add, .localSet 5, .br 3] []]
                    [.localGet 12, .call FuncId.infer_type, .localSet 13,
                     .localGet 13, .i32Eqz, .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
                     .globalGet 11, .localSet 15]],
               .localGet 13, .localGet 11, .localGet 2, .localGet 5, .localGet 6, .call FuncId.chk_app_check_dom, .i32Eqz,
               .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
               .localGet 10, .call FuncId.chk_expr_c, .localSet 10,
               .localGet 5, .i32Const 1, .i32Add, .localSet 5, .br 0]
              ⟨locP, gP, mP, []⟩
              (fun c s' => match c with
                | .br 0 => argInv s' ∧ (if s'.locals 5 = 0 then 1 else 0) < (if aloc 5 = 0 then 1 else 0)
                | .ret => True ∧ ∃ ty, ty ≠ 0 ∧ s'.stack = [ty] ∧ ArenaBudget s'.mem s'.globals l3 e3 dRem ∧
                    ∃ S' : CompleteState s'.mem s'.globals env, ArenaMono S.f3.arena S'.f3.arena ∧ S'.f3.arena.exprValid ty ∧ Spec.HasType env [] (.app fnV argV) (S'.f3.arena.denoteExpr ty)
                | _ => False)
          have hAfterPiRun : ∀ piTy mP gP AP hMonoP hpiV hpiTag hgP41 hargP locP hp0 hp1 hp2 hp4 hp5 hp6 hp10,
              afterPi piTy mP gP AP hMonoP hpiV hpiTag hgP41 hargP locP hp0 hp1 hp2 hp4 hp5 hp6 hp10 := by
            intro piTy mP gP AP hMonoP hpiV hpiTag hgP41 hargP locP hp0 hp1 hp2 hp4 hp5 hp6 hp10
            dsimp only [afterPi]
            apply wp_globalGet; rw [hgP41]; apply wp_ifElse_false (by decide); apply wp_nil
            apply wp_localGet; rw [hp10]
            refine wp_call h208 decode_chk_expr_b (by rfl) (chk_expr_field_triple' AP hpiV 8 ⟨rfl, by decide⟩ _ rfl) ?_
            rintro stDom ⟨hstkD, hgD, hmD⟩; refine ⟨[mP.read32 (exprAddr piTy + 8)], by simp [hstkD, takeResults], ?_⟩; rw [hgD, hmD]
            apply wp_localSet
            have h0s : ((0 : UInt32) <<< (2 &&& 31)) = 0 := by decide
            have hszP := AP.mem_size
            apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
            wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp2, hp5, h0s, UInt32.add_zero]
            apply wp_i32Load0 (by omega); rw [hargP]; apply wp_localSet
            have hMonoAll := hMono1.trans hMonoP
            obtain ⟨hargVP, hargDP⟩ := hMonoAll.1 _ hargV
            have hargTagEq : mP.read32 (exprAddr (m.read32 (exprAddr e + 8)) + 0) = m.read32 (exprAddr (m.read32 (exprAddr e + 8))) := by
              have h1 := S.f3.arena.expr_node_spec _ hargV; have h2 := AP.expr_node_spec _ hargVP; rw [hargDP] at h2
              cases hd : S.f3.arena.denoteExpr (m.read32 (exprAddr e + 8)) <;> rw [hd] at h1 h2 <;>
                simpa [h1.1] using h2.1
            apply wp_localGet; wasm_norm
            refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' AP hargVP 0 ⟨rfl, by decide⟩ _ rfl) ?_
            rintro stAT ⟨hstkAT, hgAT, hmAT⟩; rw [hargTagEq] at hstkAT
            refine ⟨[m.read32 (exprAddr (m.read32 (exprAddr e + 8)))], by simp [hstkAT, takeResults], ?_⟩; rw [hgAT, hmAT]
            apply wp_i32Const; apply wp_i32Eq
            apply wp_ifElse_false (by rw [beq_false_of_ne hArgNotApp]; decide)
            apply wp_localGet; wasm_norm
            refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' AP hargVP 0 ⟨rfl, by decide⟩ _ rfl) ?_
            rintro stAT2 ⟨hstkAT2, hgAT2, hmAT2⟩; rw [hargTagEq] at hstkAT2
            refine ⟨[m.read32 (exprAddr (m.read32 (exprAddr e + 8)))], by simp [hstkAT2, takeResults], ?_⟩; rw [hgAT2, hmAT2]
            apply wp_i32Const; apply wp_i32Eq
            -- `chk_expr_tag(domE)` (we don't even care what its tag is because `tag(argE) == 5` is FALSE!)
            have hdomV : AP.exprValid (mP.read32 (exprAddr piTy + 8)) := by
              have hs := AP.expr_node_spec piTy hpiV
              cases hd : AP.denoteExpr piTy <;> rw [hd] at hs
              · exact absurd hs.1 (by rw [hpiTag]; decide)
              · exact absurd hs.1 (by rw [hpiTag]; decide)
              · exact absurd hs.1 (by rw [hpiTag]; decide)
              · exact absurd hs.1 (by rw [hpiTag]; decide)
              · exact absurd hs.1 (by rw [hpiTag]; decide)
              · exact absurd hs.1 (by rw [hpiTag]; decide)
              · exact hs.2.2.1
              · exact absurd hs.1 (by rw [hpiTag]; decide)
              · exact absurd hs.1 (by rw [hpiTag]; decide)
              · exact absurd hs.1 (by rw [hpiTag]; decide)
              · exact absurd hs.1 (by rw [hpiTag]; decide)
              · exact absurd hs.1 (by rw [hpiTag]; decide)
            apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
            refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' AP hdomV 0 ⟨rfl, by decide⟩ _ rfl) ?_
            rintro stDT ⟨hstkDT, hgDT, hmDT⟩
            refine ⟨[mP.read32 (exprAddr (mP.read32 (exprAddr piTy + 8)) + 0)], by simp [hstkDT, takeResults], ?_⟩; rw [hgDT, hmDT]
            apply wp_i32Const; apply wp_i32Eq; apply wp_i32And
            apply wp_ifElse_false (by rw [beq_false_of_ne hArgNotLam]; simp [boolToU32])
            -- Now call `infer_type(argE)`!
            apply wp_localGet; wasm_norm
            refine wp_call h244 hdecI (by rfl) (hAfterPi piTy mP gP AP hMonoP hpiV hpiTag hgP41 hargP _ rfl) ?_
            rintro st2 ⟨argTy, hargTy0, hstk2, bodyDom, h233, hdecDom, hTrDom⟩
            refine ⟨[argTy], by simp [hstk2, takeResults], ?_⟩
            apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; wasm_norm
            apply wp_ifElse_false (by rw [beq_false_of_ne hargTy0]; rfl); apply wp_nil
            apply wp_globalGet; apply wp_localSet; apply wp_nil; apply wp_nil
            apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
            wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp2, hp5, hp6]
            refine wp_call h233 hdecDom (by rfl) (hTrDom _ rfl) ?_
            rintro st3 ⟨ok, hok0, hstk3, A3, hMono3, hbodyEq3, bodyInst, h132, hdecInst, hTrInst⟩
            refine ⟨[ok], by simp [hstk3, takeResults], ?_⟩
            apply wp_i32Eqz; apply wp_ifElse_false (by rw [beq_false_of_ne hok0]; rfl); apply wp_nil
            apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp10]
            obtain ⟨hpiV3, _⟩ := hMono3.1 piTy hpiV
            refine wp_call h209 decode_chk_expr_c (by rfl) (chk_expr_field_triple' A3 hpiV3 12 ⟨rfl, by decide⟩ _ rfl) ?_
            rintro stC ⟨hstkC, hgC, hmC⟩
            refine ⟨[st3.mem.read32 (exprAddr piTy + 12)], by simp [hstkC, takeResults], ?_⟩; rw [hgC, hmC]
            apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet; apply wp_br; wasm_norm
            refine ⟨⟨rfl, by simp [setAt, hp0], by simp [setAt, hp1], by simp [setAt, hp2], by simp [setAt, hp4], by simp [setAt, hp6],
              Or.inr ⟨by simp [setAt, hp5], bodyInst, h132, hdecInst, ?_⟩⟩, by simp [setAt, hp5, hal5]⟩
            simpa [setAt, hbodyEq3] using hTrInst
          by_cases hT6 : st1.mem.read32 (exprAddr fnTy) = 6
          · apply wp_ifElse_false (by rw [show st1.mem.read32 (exprAddr fnTy + 0) = 6 by simpa using hT6]; decide); apply wp_nil
            obtain ⟨hg1_41, harg1⟩ := hTag6 hT6
            refine wp_conseq (hAfterPiRun fnTy st1.mem st1.globals A1 (ArenaMono.refl A1) hfnTyV1 hT6 hg1_41 harg1 aloc hal0 hal1 hal2 hal4 hal5 hal6 hal10) ?_
            rintro c s' h; cases c with
            | br n => cases n with | zero => exact ⟨h.1, by rw [← haMeas]; exact h.2⟩ | succ _ => cases h
            | ret => exact ⟨Or.inr trivial, h.2⟩
            | normal => cases h
          · apply wp_ifElse_true (by
              have hne : st1.mem.read32 (exprAddr fnTy + 0) ≠ 6 := by simpa using hT6
              rw [show (st1.mem.read32 (exprAddr fnTy + 0) != 6) = true by rw [bne_iff_ne]; exact hne]; decide)
            apply wp_localGet; apply wp_localGet; apply wp_i32GtU; rw [hal5, hal6]
            apply wp_ifElse_false (by decide); apply wp_nil
            apply wp_localGet; rw [hal10]
            refine wp_call h185 decode_whnf (by rfl) (hTagNe6 hT6 _ rfl) ?_
            rintro stW ⟨piTy, hstkW, AW, hMonoW', hpiV, hpiTag, hgW41, hargW'⟩
            refine ⟨[piTy], by simp [hstkW, takeResults], ?_⟩
            apply wp_localSet; apply wp_localGet; wasm_norm
            refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' AW hpiV 0 ⟨rfl, by decide⟩ _ rfl) ?_
            rintro stTW ⟨hstkTW, hgTW, hmTW⟩; rw [show stW.mem.read32 (exprAddr piTy + 0) = 6 by simpa using hpiTag] at hstkTW
            refine ⟨[6], by simp [hstkTW, takeResults], ?_⟩; rw [hgTW, hmTW]
            apply wp_i32Const; apply wp_i32Ne
            apply wp_ifElse_false (by decide); apply wp_nil; apply wp_nil
            refine wp_conseq (hAfterPiRun piTy stW.mem stW.globals AW hMonoW' hpiV hpiTag hgW41 hargW' (setAt aloc 10 piTy)
              (by simp [setAt, hal0]) (by simp [setAt, hal1]) (by simp [setAt, hal2]) (by simp [setAt, hal4])
              (by simp [setAt, hal5]) (by simp [setAt, hal6]) (by simp [setAt])) ?_
            rintro c s' h; cases c with
            | br n => cases n with | zero => exact ⟨h.1, by rw [← haMeas]; exact h.2⟩ | succ _ => cases h
            | ret => exact ⟨Or.inr trivial, h.2⟩
            | normal => cases h
        · -- Iteration 2 (`i = 1 ≥ 1`): instantiate `bodyE` with `argE`, restore `g 10 := sp0`, cache-put, return `resTy`!
          apply wp_localGet; apply wp_localGet; apply wp_i32GeU; rw [hal5, hal4]
          apply wp_ifElse_true (by decide)
          apply wp_localGet; apply wp_localGet; apply wp_i32GtU; rw [hal4, hal6]
          apply wp_ifElse_true (by decide)
          have h0s : ((0 : UInt32) <<< (2 &&& 31)) = 0 := by decide
          apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
          apply wp_localGet; apply wp_localGet; apply wp_i32Sub; apply wp_i32Const
          wasm_norm; simp only [hal2, hal6, hal4, h0s, UInt32.add_zero]
          refine wp_call h132 hdecInst (by rfl) (hTrInst _ rfl) ?_
          rintro st4 ⟨resTy, hres0, hstk4, B2, S2, hMono2, hresV2, hTyp2, hTrPut⟩
          refine ⟨[resTy], by simp [hstk4, takeResults], ?_⟩
          apply wp_localSet; apply wp_nil
          apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hal2]
          apply wp_globalSet
          have hCtxFor0 : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], setAt st4.globals 10 (g 10), st4.mem, []⟩) r2CtxForInstrs
              (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = setAt st4.globals 10 (g 10) ∧ st'.mem = st4.mem)) := by
            rintro _ rfl; unfold r2CtxForInstrs FuncPost; apply wp_globalGet
            rw [show setAt st4.globals 10 (g 10) 6 = 0 by simp [setAt, B2.lctxEmpty]]
            apply wp_i32Eqz; apply wp_ifElse_true (by decide); apply wp_i32Const; apply wp_ret
            exact ⟨Or.inr rfl, rfl, rfl, rfl⟩
          apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hal0]
          refine wp_call h121 decode_r2_ctx_for (by rfl) (hCtxFor0 _ rfl) ?_
          rintro stCF ⟨hstkCF, hgCF, hmCF⟩; refine ⟨[0], by simp [hstkCF, takeResults], ?_⟩; rw [hgCF, hmCF]
          apply wp_localSet
          apply wp_localGet; apply wp_localGet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hal0]
          refine wp_call h231 decode_chk_infer_cache_put (by rfl) (hTrPut _ rfl) ?_
          rintro ⟨loc5, g5, m5, stk5⟩ ⟨_, hg5, B3, S3, hMono3⟩; dsimp only at hg5 B3 S3 hMono3 ⊢; subst hg5
          refine ⟨[], by simp [takeResults], ?_⟩
          apply wp_globalGet; apply wp_localGet; apply wp_i32Eq; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hal1]
          apply wp_ifElse_true (by simp [boolToU32])
          apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          apply wp_ret
          obtain ⟨hresV3, hresD3⟩ := hMono3.1 resTy hresV2
          exact ⟨Or.inr trivial, resTy, hres0, rfl, B3, S3, hMono2.trans hMono3, hresV3, by rw [hresD3]; exact hTyp2⟩

end Proofs.Completeness
