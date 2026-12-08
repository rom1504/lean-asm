import Proofs.WhnfDefEqSound.WhnfCore

/-!
  `Proofs.WhnfDefEqSound.WhnfZeta` — Zero-Contract Wasm32 Bytecode Proof for
  **Zeta reduction** (`let x : A := v in body → body[v/0]`) directly on the
  real 2,798-byte `rawBody_whnf_eval` (func 183).
-/

namespace Proofs.WhnfDefEqSound

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec

/--
  **Zero-Contract Zeta Reduction (`$whnf_eval(let x : A := v in body, 0)`)**:
  Directly on real 2,798-byte `rawBody_whnf_eval`, reducing `LetE` when `body` is closed
  (`lbr(body) = 0`, `WhnfFastPath`) or `body = .bvar 0` (`val` is `WhnfFastPath`), calling
  real `$expr_instantiate1` (84), `$stat_inc` (5), and `$r2_rebuild_app` (152).
  Restores `globals = g`, modifies ONLY `[0x18, 0x1C)` (preserving `ArenaValid` identically!),
  and proves `Spec.IsDefEq env lctx (.letE n ty val body) (denote w)`!
-/
theorem whnf_eval_zeta_triple {envM : ModuleEnv} (H : WhnfCoreEnv envM)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e : UInt32} {nm : VName} {tyV valV bdV : VExpr}
    (heV : A.exprValid e) (heD : A.denoteExpr e = .letE nm tyV valV bdV)
    (hBodyCase : (bdV.looseBVarRange = 0 ∧ WhnfFastPath bdV) ∨ (bdV = .bvar 0 ∧ WhnfFastPath valV))
    {body : FuncBody} (hdec : Decode.decodeBody rawBody_whnf_eval = some body) :
    let valPtr := m.read32 (exprAddr e + 12)
    let bdPtr  := m.read32 (exprAddr e + 16)
    let resPtr := if bdV.looseBVarRange == 0 then bdPtr else valPtr
    WasmTriple envM
      (fun st => st = ⟨initLocals [e, 0], g, m, []⟩)
      body.instrs
      (FuncPost (fun st' =>
        st'.stack = [resPtr] ∧ st'.globals = g ∧
        st'.mem.sizeBytes = m.sizeBytes ∧
        (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → st'.mem.read8 x = m.read8 x) ∧
        A.exprValid resPtr ∧
        Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr resPtr))) := by
  intro valPtr bdPtr resPtr
  have hns := A.expr_node_spec e heV; rw [heD] at hns
  obtain ⟨_, _, _, _, hvalV, hvalD, hbdV, hbdD⟩ := hns
  have heNe0 : (e == 0) = false := beq_false_of_ne (A.expr_valid_ne0 e heV)
  have htagE : (A.denoteExpr e).tag = 7 := by rw [heD]; rfl
  obtain ⟨hresV, hresFast, hresDen⟩ :
      A.exprValid resPtr ∧ WhnfFastPath (A.denoteExpr resPtr) ∧
      A.denoteExpr resPtr = bdV.instantiate1 valV := by
    rcases hBodyCase with ⟨hlbr0, hbf⟩ | ⟨hbd0, hvf⟩
    · have hEq : resPtr = bdPtr := by simp [resPtr, hlbr0]
      rw [hEq, hbdD]; refine ⟨hbdV, hbf, ?_⟩
      unfold VExpr.instantiate1
      exact (VExpr.instantiate1At_of_lbr_le valV bdV 0 (by omega)).symm
    · have hlbr1 : bdV.looseBVarRange = 1 := by rw [hbd0]; rfl
      have hEq : resPtr = valPtr := by simp [resPtr, hlbr1]
      rw [hEq, hvalD]; refine ⟨hvalV, hvf, ?_⟩
      rw [hbd0]; simp [VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars_zero]
  have hdeq : Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr resPtr) := by
    rw [heD, hresDen]; exact Spec.IsDefEq.zeta nm tyV valV bdV
  obtain ⟨instRest, hdecInst⟩ := decode_expr_instantiate1_prefix
  obtain ⟨projBody, constBody, loopRest, afterLoop, hbody⟩ :=
    decode_whnf_eval_core hdec
  subst hbody; rintro _ rfl
  apply wp_localGet; wasm_norm; apply wp_localSet
  apply wp_globalGet; wasm_norm; apply wp_localSet
  apply wp_i32Const; apply wp_localSet
  apply wp_i32Const; apply wp_localSet
  refine wp_loop (fun s => s = _) (fun _ => 0) rfl (fun _ _ ⟨hs, _⟩ => ?_)
  subst hs
  apply wp_block
  apply wp_localGet; wasm_norm; apply wp_i32Eqz; wasm_norm
  apply wp_ifElse_true (by decide)
  unfold whnfPhaseAInstrs
  apply wp_localGet; wasm_norm; apply wp_i32Eqz; wasm_norm
  apply wp_ifElse_false (by simp [boolToU32_ne_zero, heNe0]); apply wp_nil; dsimp only
  apply wp_i32Const; apply wp_i32Const; apply wp_localGet; wasm_norm
  wasm_call H.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A heV)
  · rfl
  · rintro st1 ⟨hstk1, hg1, hm1⟩
    rw [hstk1, hg1, hm1]; refine ⟨[(A.denoteExpr e).tag], rfl, ?_⟩
    apply wp_i32Shl; apply wp_i32And; wasm_norm
    apply wp_ifElse_false (by rw [htagE]; exact whnfNonFast_mask_zero (Or.inr (Or.inl rfl)))
    apply wp_nil; dsimp only
    apply wp_i32Const; apply wp_localSet
    apply wp_i32Const; apply wp_localSet
    apply wp_i32Const; apply wp_localSet
    apply wp_localGet; wasm_norm
    apply wp_ifElse_false (by simp [setAt, initLocals]); apply wp_nil; dsimp only
    apply wp_localGet; wasm_norm; apply wp_localSet
    apply wp_globalGet; wasm_norm; apply wp_localSet
    apply wp_localGet; wasm_norm; apply wp_localSet
    apply wp_i32Const; apply wp_localSet; apply wp_nil; dsimp only
    apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Ne; wasm_norm
    apply wp_ifElse_true (by simp [boolToU32])
    apply wp_block
    refine wp_loop
      (fun s =>
        (s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧ s.locals 9 = g 9 ∧ s.locals 4 = 0 ∧
         s.locals 19 = 0 ∧ s.locals 10 = e ∧ s.locals 13 = 0) ∨
        (s.globals = g ∧ s.mem.sizeBytes = m.sizeBytes ∧
         (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → s.mem.read8 x = m.read8 x) ∧
         s.stack = [] ∧ s.locals 9 = g 9 ∧ s.locals 4 = 0 ∧
         s.locals 19 = 0 ∧ s.locals 10 = resPtr ∧ s.locals 13 = 1))
      (fun s => if s.locals 13 == 0 then 1 else 0)
      (Or.inl ⟨rfl, rfl, rfl, by simp [setAt], by simp [setAt], by simp [setAt], by simp [setAt, initLocals], by simp [setAt]⟩)
      (fun k s ⟨hinv, hmeas⟩ => ?_)
    rcases hinv with ⟨hgS, hmS, hstkS, h9S, h4S, h19S, h10S, h13S⟩ |
                     ⟨hgS, hszS, hmemS, hstkS, h9S, h4S, h19S, h10S, h13S⟩
    · cases s with | mk locS gS mS stkS =>
      simp only at hgS hmS hstkS h9S h4S h19S h10S h13S hmeas
      subst gS mS stkS
      unfold whnfUnwindInstrs whnfBetaInstrs whnfZetaFVarInstrs
      simp only [List.cons_append, List.nil_append]
      apply wp_block
      refine wp_loop (fun s => s = ⟨locS, g, m, []⟩) (fun _ => 0) rfl ?_
      rintro _ _ ⟨rfl, _⟩
      apply wp_localGet; rw [h10S]
      wasm_call H.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A heV)
      · rfl
      · rintro st2 ⟨hstk2, hg2, hm2⟩
        rw [hstk2, hg2, hm2]; refine ⟨[(A.denoteExpr e).tag], rfl, ?_⟩
        apply wp_localSet
        apply wp_localGet; wasm_norm; rw [htagE]
        apply wp_i32Const; apply wp_i32Eq; wasm_norm
        apply wp_ifElse_false (by decide); apply wp_nil; dsimp only
        apply wp_localGet; wasm_norm
        apply wp_i32Const; apply wp_i32Eq; wasm_norm
        apply wp_ifElse_false (by decide); apply wp_nil; dsimp only
        apply wp_br; dsimp only
        apply wp_globalGet; apply wp_localGet
        rw [show setAt locS 11 7 9 = g 9 from by simp [setAt, h9S]]
        apply wp_i32Sub; rw [UInt32.sub_self]; apply wp_i32Const; apply wp_i32ShrU
        apply wp_localSet
        apply wp_localGet
        rw [show setAt (setAt locS 11 7) 12 ((0 : UInt32) >>> ((2 : UInt32) &&& 31)) 10 = e from by simp [setAt, h10S]]
        wasm_call H.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A heV)
        · rfl
        · rintro st3 ⟨hstk3, hg3, hm3⟩
          rw [hstk3, hg3, hm3]; refine ⟨[(A.denoteExpr e).tag], rfl, ?_⟩
          apply wp_localSet
          apply wp_localGet; wasm_norm; rw [htagE]
          apply wp_i32Const; apply wp_i32Eq; wasm_norm
          apply wp_ifElse_false (by decide); apply wp_nil; dsimp only
          apply wp_localGet; wasm_norm
          apply wp_i32Const; apply wp_i32Eq; wasm_norm
          apply wp_ifElse_true (by decide)
          apply wp_localGet; wasm_norm; rw [h10S]
          wasm_call H.h127 decode_r2_expr_d (r2_expr_field_triple envM A (off := 16) rfl (by decide) heV)
          · rfl
          · rintro st4 ⟨hstk4, hg4, hm4⟩
            rw [hstk4, hg4, hm4]; refine ⟨[bdPtr], rfl, ?_⟩
            apply wp_localGet; wasm_norm; rw [h10S]
            wasm_call H.h126 decode_r2_expr_c (r2_expr_field_triple envM A (off := 12) rfl (by decide) heV)
            · rfl
            · rintro st5 ⟨hstk5, hg5, hm5⟩
              rw [hstk5, hg5, hm5]; refine ⟨[valPtr], rfl, ?_⟩
              have hInstTriple : WasmTriple envM
                  (fun st => st = ⟨initLocals [bdPtr, valPtr], g, m, []⟩)
                  (exprInstantiate1Prefix ++ instRest)
                  (FuncPost (fun st' => st'.stack = [resPtr] ∧ st'.globals = g ∧ st'.mem = m)) := by
                rcases hBodyCase with ⟨hlbr0, _⟩ | ⟨hbd0, _⟩
                · have hEq : resPtr = bdPtr := by simp [resPtr, hlbr0]
                  rw [hEq]
                  exact hoare_conseq_post (expr_instantiate1_closed_triple envM A hbdV (by rw [hbdD]; exact hlbr0))
                    (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
                · have hlbr1 : bdV.looseBVarRange = 1 := by rw [hbd0]; rfl
                  have hEq : resPtr = valPtr := by simp [resPtr, hlbr1]
                  rw [hEq]
                  exact hoare_conseq_post (expr_instantiate1_bvar0_triple envM A hbdV (by rw [hbdD]; exact hbd0))
                    (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
              wasm_call H.h84 hdecInst hInstTriple
              · rfl
              · rintro st6 ⟨hstk6, hg6, hm6⟩
                rw [hstk6, hg6, hm6]; refine ⟨[resPtr], rfl, ?_⟩
                apply wp_localSet; apply wp_i32Const; apply wp_localSet
                apply wp_i32Const
                have h18 : (0x18 : UInt32).toNat = 24 := rfl
                have hszM : (0x18 : UInt32).toNat + 4 ≤ m.sizeBytes := by
                  have := A.mem_size; unfold Kernel.memSizeBytes at this; rw [h18]; omega
                wasm_call H.h5 decode_stat_inc (stat_inc_triple envM 0x18 g m hszM (by decide))
                · rfl
                · rintro st7 ⟨hstk7, hg7, hsz7, hmem7⟩
                  rw [hstk7, hg7]; refine ⟨[], rfl, ?_⟩
                  apply wp_br
                  refine ⟨Or.inr ⟨rfl, hsz7, fun x hx => hmem7 x (by unfold WhnfScratchRegion at hx; rw [h18]; omega),
                    rfl, by simp [setAt, h9S], by simp [setAt, h4S], by simp [setAt, h19S],
                    by simp [setAt], by simp [setAt]⟩, by simp [setAt, h13S] at hmeas ⊢; omega⟩
    · cases s with | mk locS gS mS stkS =>
      simp only at hgS hszS hmemS hstkS h9S h4S h19S h10S h13S
      subst gS stkS
      let A' : ArenaValid mS g env lctx :=
        ArenaValid.of_whnf_scratch_mod A hszS hmemS (fun _ _ _ _ _ => rfl)
      exact wp_whnf_main_exit_fast H A' h10S h9S hresV hresFast (by
        dsimp only; apply wp_nil; dsimp only
        exact wp_whnf_epilogue_ret H (m := mS) (g := g) (w := resPtr) (loopRest := loopRest)
          (by simp [setAt, h13S]) (by simp [setAt, h19S]) (by simp [setAt, h4S])
          (by simp [setAt, h9S]) (by simp [setAt, h10S]) (fun _ h => h)
          ⟨Or.inr rfl, rfl, rfl, hszS, hmemS, hresV, hdeq⟩)

end Proofs.WhnfDefEqSound
