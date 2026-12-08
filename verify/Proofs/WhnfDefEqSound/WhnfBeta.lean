import Proofs.WhnfDefEqSound.WhnfZeta

/-!
  `Proofs.WhnfDefEqSound.WhnfBeta` — Zero-Contract Wasm32 Bytecode Proofs for
  Beta Reduction (`$whnf_eval` func 183, 2,798 bytes) and Top-Level `$whnf_core` (func 184)
  Soundness (`byteExecRaw`) over MData, Beta, Zeta, and Fast-Path!
-/

namespace Proofs.WhnfDefEqSound

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec

/--
  **Zero-Contract Beta Reduction (`$whnf_eval((λ x : A, body) arg, 0)`)**:
  Directly on real 2,798-byte `rawBody_whnf_eval`, unwinding `App` via real `$r2_spa_push` (149),
  popping `arg`, reducing via real `$expr_instantiate1` (84), incrementing stat counter via real
  `$stat_inc` (5), and returning via real `$r2_rebuild_app` (152).
  Restores `globals = g` (`g_sp_a` back to `base_sp`!), modifies ONLY `WhnfScratchRegion`
  (preserving `ArenaValid` identically!), and proves `Spec.IsDefEq env lctx (.app (.lam n dom bd bi) arg) (denote w)`!
-/
theorem whnf_eval_beta_triple {envM : ModuleEnv} (H : WhnfCoreEnv envM)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e : UInt32} {nm : VName} {domV bdV argV : VExpr} {bi : UInt32}
    (heV : A.exprValid e) (heD : A.denoteExpr e = .app (.lam nm domV bdV bi) argV)
    (hSpaLo : 0x3A000000 ≤ (g 9).toNat) (hSpaHi : (g 9).toNat < 0x3AFFFFF0)
    (hBodyCase : (bdV.looseBVarRange = 0 ∧ WhnfFastPath bdV) ∨ (bdV = .bvar 0 ∧ WhnfFastPath argV))
    {body : FuncBody} (hdec : Decode.decodeBody rawBody_whnf_eval = some body) :
    let fnPtr  := m.read32 (exprAddr e + 4)
    let argPtr := m.read32 (exprAddr e + 8)
    let bdPtr  := m.read32 (exprAddr fnPtr + 12)
    let resPtr := if bdV.looseBVarRange == 0 then bdPtr else argPtr
    WasmTriple envM
      (fun st => st = ⟨initLocals [e, 0], g, m, []⟩)
      body.instrs
      (FuncPost (fun st' =>
        st'.stack = [resPtr] ∧ st'.globals = g ∧
        st'.mem.sizeBytes = m.sizeBytes ∧
        (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → st'.mem.read8 x = m.read8 x) ∧
        A.exprValid resPtr ∧
        Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr resPtr))) := by
  intro fnPtr argPtr bdPtr resPtr
  have hnsE := A.expr_node_spec e heV; rw [heD] at hnsE
  obtain ⟨_, hfnV, hfnD, hargV, hargD⟩ := hnsE
  have hnsFn := A.expr_node_spec fnPtr hfnV; rw [hfnD] at hnsFn
  obtain ⟨_, _, _, _, hbdV, hbdD, _⟩ := hnsFn
  have heNe0 : (e == 0) = false := beq_false_of_ne (A.expr_valid_ne0 e heV)
  have htagE : (A.denoteExpr e).tag = 4 := by rw [heD]; rfl
  have htagFn : (A.denoteExpr fnPtr).tag = 5 := by rw [hfnD]; rfl
  obtain ⟨hresV, hresFast, hresDen⟩ :
      A.exprValid resPtr ∧ WhnfFastPath (A.denoteExpr resPtr) ∧
      A.denoteExpr resPtr = bdV.instantiate1 argV := by
    rcases hBodyCase with ⟨hlbr0, hbf⟩ | ⟨hbd0, haf⟩
    · have hEq : resPtr = bdPtr := by simp [resPtr, hlbr0]
      rw [hEq, hbdD]; refine ⟨hbdV, hbf, ?_⟩
      unfold VExpr.instantiate1
      exact (VExpr.instantiate1At_of_lbr_le argV bdV 0 (by omega)).symm
    · have hlbr1 : bdV.looseBVarRange = 1 := by rw [hbd0]; rfl
      have hEq : resPtr = argPtr := by simp [resPtr, hlbr1]
      rw [hEq, hargD]; refine ⟨hargV, haf, ?_⟩
      rw [hbd0]; simp [VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars_zero]
  have hdeq : Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr resPtr) := by
    rw [heD, hresDen]; exact Spec.IsDefEq.beta nm domV bdV argV bi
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
    apply wp_ifElse_false (by rw [htagE]; exact whnfNonFast_mask_zero (Or.inl rfl))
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
    apply wp_ifElse_true (by simp [setAt, initLocals, boolToU32])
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
      refine wp_loop
        (fun s =>
          (s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧ s.locals 9 = g 9 ∧ s.locals 4 = 0 ∧
           s.locals 19 = 0 ∧ s.locals 10 = e ∧ s.locals 13 = 0) ∨
          (s.globals = setAt g 9 (g 9 + 4) ∧ s.mem.sizeBytes = m.sizeBytes ∧
           s.mem.read32 (g 9) = argPtr ∧
           (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → s.mem.read8 x = m.read8 x) ∧
           s.stack = [] ∧ s.locals 9 = g 9 ∧ s.locals 4 = 0 ∧
           s.locals 19 = 0 ∧ s.locals 10 = fnPtr ∧ s.locals 13 = 0))
        (fun s => if s.globals 9 == g 9 then 1 else 0)
        (Or.inl ⟨rfl, rfl, rfl, h9S, h4S, h19S, h10S, h13S⟩)
        (fun ku su ⟨hinvU, hmeasU⟩ => ?_)
      rcases hinvU with ⟨hgU, hmU, hstkU, h9U, h4U, h19U, h10U, h13U⟩ |
                        ⟨hgU, hszU, hargMem, hmemU, hstkU, h9U, h4U, h19U, h10U, h13U⟩
      · cases su with | mk locU gU mU stkU =>
        simp only at hgU hmU hstkU h9U h4U h19U h10U h13U hmeasU
        subst gU mU stkU
        apply wp_localGet; rw [h10U]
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
          apply wp_ifElse_true (by decide)
          apply wp_localGet; wasm_norm; rw [h10U]
          wasm_call H.h125 decode_r2_expr_b (r2_expr_field_triple envM A (off := 8) rfl (by decide) heV)
          · rfl
          · rintro st3 ⟨hstk3, hg3, hm3⟩
            rw [hstk3, hg3, hm3]; refine ⟨[argPtr], rfl, ?_⟩
            wasm_call H.h149 decode_r2_spa_push (r2_spa_push_triple envM argPtr g m hSpaLo hSpaHi A.mem_size)
            · rfl
            · rintro st4 ⟨hstk4, hg4, hsz4, harg4, hmem4⟩
              rw [hstk4, hg4]; refine ⟨[1], rfl, ?_⟩
              apply wp_i32Eqz; wasm_norm
              apply wp_ifElse_false (by decide); apply wp_nil; dsimp only
              let A4 : ArenaValid st4.mem (setAt g 9 (g 9 + 4)) env lctx :=
                ArenaValid.of_whnf_scratch_mod A hsz4
                  (fun x hx => hmem4 x (by unfold WhnfScratchRegion at hx; omega))
                  (fun i hi9 _ _ _ => by simp [setAt, beq_false_of_ne hi9])
              apply wp_localGet; wasm_norm; rw [h10U]
              wasm_call H.h124 decode_r2_expr_a (r2_expr_field_triple envM A4 (off := 4) rfl (by decide) heV)
              · rfl
              · rintro st5 ⟨hstk5, hg5, hm5⟩
                have hfnEq : st4.mem.read32 (exprAddr e + 4) = fnPtr := by
                  have hlt := A.expr_valid_lt e heV; have hae := exprAddr_toNat e hlt
                  have h4e : (exprAddr e + 4).toNat = (exprAddr e).toNat + 4 := by
                    rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; unfold exprMaxEntries at hlt; omega
                  have hag : memAgreeOn m st4.mem 0x2C 0x36000000 :=
                    fun a ha1 ha2 => (hmem4 a (by omega)).symm
                  exact (read32_eq_of_memAgreeOn hag (by omega)
                    (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
                rw [hstk5, hg5, hm5, hfnEq]; refine ⟨[fnPtr], rfl, ?_⟩
                apply wp_localSet; apply wp_br
                have hgNe : (g 9 + 4 == g 9) = false := by
                  apply beq_false_of_ne; intro heq
                  have h1 : (g 9 + 4).toNat = (g 9).toNat + 4 := by
                    rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; omega
                  have := congrArg UInt32.toNat heq; omega
                refine ⟨Or.inr ⟨rfl, hsz4, harg4,
                  fun x hx => hmem4 x (by unfold WhnfScratchRegion at hx; omega),
                  rfl, by wasm_norm; exact h9U, by wasm_norm; exact h4U,
                  by wasm_norm; exact h19U, by wasm_norm, by wasm_norm; exact h13U⟩,
                  by simp [setAt, hgNe] at hmeasU ⊢; omega⟩
      · cases su with | mk locU gU mU stkU =>
        simp only at hgU hszU hargMem hmemU hstkU h9U h4U h19U h10U h13U
        subst gU stkU
        let AU : ArenaValid mU (setAt g 9 (g 9 + 4)) env lctx :=
          ArenaValid.of_whnf_scratch_mod A hszU hmemU (fun i hi9 _ _ _ => by simp [setAt, beq_false_of_ne hi9])
        apply wp_localGet; rw [h10U]
        wasm_call H.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM AU hfnV)
        · rfl
        · rintro st2 ⟨hstk2, hg2, hm2⟩
          have htagFn' : (AU.denoteExpr fnPtr).tag = 5 := htagFn
          rw [hstk2, hg2, hm2]; refine ⟨[(AU.denoteExpr fnPtr).tag], rfl, ?_⟩
          apply wp_localSet
          apply wp_localGet; wasm_norm; rw [htagFn']
          apply wp_i32Const; apply wp_i32Eq; wasm_norm
          apply wp_ifElse_false (by decide); apply wp_nil; dsimp only
          apply wp_localGet; wasm_norm
          apply wp_i32Const; apply wp_i32Eq; wasm_norm
          apply wp_ifElse_false (by decide); apply wp_nil; dsimp only
          apply wp_br; dsimp only
          apply wp_globalGet; wasm_norm; apply wp_localGet
          rw [show setAt locU 11 5 9 = g 9 from by simp [setAt, h9U]]
          apply wp_i32Sub
          have hsub4 : (g 9 + 4) - g 9 = 4 := by rw [UInt32.add_comm, UInt32.add_sub_cancel]
          rw [hsub4]; apply wp_i32Const; apply wp_i32ShrU
          have hshr1 : ((4 : UInt32) >>> ((2 : UInt32) &&& 31)) = 1 := by decide
          rw [hshr1]; apply wp_localSet
          apply wp_localGet
          rw [show setAt (setAt locU 11 5) 12 1 10 = fnPtr from by simp [setAt, h10U]]
          wasm_call H.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM AU hfnV)
          · rfl
          · rintro st3 ⟨hstk3, hg3, hm3⟩
            rw [hstk3, hg3, hm3]; refine ⟨[(AU.denoteExpr fnPtr).tag], rfl, ?_⟩
            apply wp_localSet
            apply wp_localGet; wasm_norm; rw [htagFn']
            apply wp_i32Const; apply wp_i32Eq; wasm_norm
            apply wp_ifElse_true (by decide)
            apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32GtU; wasm_norm
            apply wp_ifElse_true (by decide)
            apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
            apply wp_localGet; wasm_norm; rw [h10U]
            wasm_call H.h126 decode_r2_expr_c (r2_expr_field_triple envM AU (off := 12) rfl (by decide) hfnV)
            · rfl
            · rintro st4 ⟨hstk4, hg4, hm4⟩
              have hbdEq : mU.read32 (exprAddr fnPtr + 12) = bdPtr := by
                have hlt := A.expr_valid_lt fnPtr hfnV; have haf := exprAddr_toNat fnPtr hlt
                have h12f : (exprAddr fnPtr + 12).toNat = (exprAddr fnPtr).toNat + 12 := by
                  rw [UInt32.toNat_add]; have : (12 : UInt32).toNat = 12 := rfl; unfold exprMaxEntries at hlt; omega
                have hag : memAgreeOn m mU 0x2C 0x36000000 :=
                  fun a ha1 ha2 => (hmemU a (by unfold WhnfScratchRegion; omega)).symm
                exact (read32_eq_of_memAgreeOn hag
                  (by omega) (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
              rw [hstk4, hg4, hm4, hbdEq]; refine ⟨[bdPtr], rfl, ?_⟩
              wasm_call H.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM AU hbdV)
              · rfl
              · rintro st5 ⟨hstk5, hg5, hm5⟩
                rw [hstk5, hg5, hm5]; refine ⟨[(AU.denoteExpr bdPtr).tag], rfl, ?_⟩
                apply wp_i32Const; apply wp_i32Ne; apply wp_i32Or
                have hfnLt := A.expr_valid_lt fnPtr hfnV
                have haf := exprAddr_toNat fnPtr hfnLt
                have h5m : (5 : UInt32) &&& 31 = 5 := by decide
                have haddr20 : (0x06800014 : UInt32) + (fnPtr <<< (5 &&& 31)) = exprAddr fnPtr + 20 := by
                  rw [h5m]; unfold exprAddr
                  have h20 : (0x06800014 : UInt32) = 0x06800000 + 20 := rfl
                  rw [h20, UInt32.add_assoc, UInt32.add_comm 20 (fnPtr <<< 5), ← UInt32.add_assoc]
                have hbd20 : ((0x06800014 : UInt32) + (fnPtr <<< (5 &&& 31))).toNat + 4 ≤ mU.sizeBytes := by
                  rw [haddr20, UInt32.toNat_add, hszU]
                  have : (20 : UInt32).toNat = 20 := rfl
                  have := A.mem_size; unfold exprMaxEntries at hfnLt; unfold Kernel.memSizeBytes at this; omega
                apply wp_i32Const; apply wp_localGet; wasm_norm; rw [h10U]
                apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
                apply wp_i32Load (ea := (0x06800014 : UInt32) + (fnPtr <<< (5 &&& 31))) (by simp [effectiveAddr_zero]) hbd20
                apply wp_i32Eqz; apply wp_i32Or
                apply wp_ifElse_true (by
                  cases ((AU.denoteExpr bdPtr).tag != 5) <;>
                  cases (mU.read32 ((0x06800014 : UInt32) + (fnPtr <<< (5 &&& 31))) == 0) <;>
                  simp [setAt, boolToU32])
                apply wp_globalGet; wasm_norm; apply wp_i32Const; apply wp_i32Sub
                have hpop : (g 9 + 4) - 4 = g 9 := UInt32.add_sub_cancel (g 9) 4
                rw [hpop]; apply wp_globalSet
                have hgRest : setAt (setAt g 9 (g 9 + 4)) 9 (g 9) = g := by
                  funext i; unfold setAt; by_cases hi : i = 9
                  · subst hi; simp
                  · simp [beq_false_of_ne hi]
                rw [hgRest]
                apply wp_globalGet
                have hbdSpa : (g 9).toNat + 4 ≤ mU.sizeBytes := by
                  rw [hszU]; have := A.mem_size; unfold Kernel.memSizeBytes at this; omega
                apply wp_i32Load (ea := g 9) (by simp [effectiveAddr_zero]) hbdSpa
                rw [hargMem]; apply wp_localSet
                let AU' : ArenaValid mU g env lctx :=
                  ArenaValid.of_whnf_scratch_mod A hszU hmemU (fun _ _ _ _ _ => rfl)
                apply wp_localGet; wasm_norm; rw [h10U]
                wasm_call H.h126 decode_r2_expr_c (r2_expr_field_triple envM AU' (off := 12) rfl (by decide) hfnV)
                · rfl
                · rintro st6 ⟨hstk6, hg6, hm6⟩
                  rw [hstk6, hg6, hm6, hbdEq]; refine ⟨[bdPtr], rfl, ?_⟩
                  apply wp_localGet; wasm_norm
                  have hInstTriple : WasmTriple envM
                      (fun st => st = ⟨initLocals [bdPtr, argPtr], g, mU, []⟩)
                      (exprInstantiate1Prefix ++ instRest)
                      (FuncPost (fun st' => st'.stack = [resPtr] ∧ st'.globals = g ∧ st'.mem = mU)) := by
                    rcases hBodyCase with ⟨hlbr0, _⟩ | ⟨hbd0, _⟩
                    · have hEq : resPtr = bdPtr := by simp [resPtr, hlbr0]
                      rw [hEq]
                      exact hoare_conseq_post (expr_instantiate1_closed_triple envM AU' hbdV (by change (A.denoteExpr bdPtr).looseBVarRange = 0; rw [hbdD]; exact hlbr0))
                        (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
                    · have hlbr1 : bdV.looseBVarRange = 1 := by rw [hbd0]; rfl
                      have hEq : resPtr = argPtr := by simp [resPtr, hlbr1]
                      rw [hEq]
                      exact hoare_conseq_post (expr_instantiate1_bvar0_triple envM AU' hbdV (by change A.denoteExpr bdPtr = .bvar 0; rw [hbdD]; exact hbd0))
                        (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
                  wasm_call H.h84 hdecInst hInstTriple
                  · rfl
                  · rintro st7 ⟨hstk7, hg7, hm7⟩
                    rw [hstk7, hg7, hm7]; refine ⟨[resPtr], rfl, ?_⟩
                    apply wp_localSet; apply wp_i32Const; apply wp_localSet
                    apply wp_i32Const
                    have h18 : (0x18 : UInt32).toNat = 24 := rfl
                    have hsz18 : (0x18 : UInt32).toNat + 4 ≤ mU.sizeBytes := by
                      rw [hszU, h18]; have := A.mem_size; unfold Kernel.memSizeBytes at this; omega
                    wasm_call H.h5 decode_stat_inc (stat_inc_triple envM 0x18 g mU hsz18 (by decide))
                    · rfl
                    · rintro st8 ⟨hstk8, hg8, hsz8, hmem8⟩
                      rw [hstk8, hg8]; refine ⟨[], rfl, ?_⟩
                      apply wp_br
                      refine ⟨Or.inr ⟨rfl, hsz8.trans hszU,
                        fun x hx => (hmem8 x (by unfold WhnfScratchRegion at hx; rw [h18]; omega)).trans (hmemU x hx),
                        rfl, by simp [setAt, h9U], by simp [setAt, h4U],
                        by simp [setAt, h19U], by simp [setAt], by simp [setAt]⟩,
                        by simp [setAt, h13S] at hmeas ⊢; omega⟩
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

-- =============================================================================
-- 2. Unified Zero-Contract `$whnf_core` (func 184) Soundness over `byteExecRaw`
-- =============================================================================

/-- Core WHNF-reducible fragment handled directly by real 2,798-byte `$whnf_eval(e, 0)`
    with zero unproven callee hypotheses:
    - Fast-path (`BVar`, `Sort`, `Lam`, `ForallE`, `LitNat`, `LitStr`)
    - `MData` stripping (`mdata inner`)
    - Beta reduction (`(λ x : A, body) arg`)
    - Zeta reduction (`let x : A := v in body`) -/
inductive WhnfCoreFragment {m g env lctx} (A : ArenaValid m g env lctx) : UInt32 → Prop
  | fast {e : UInt32} :
      A.exprValid e → WhnfFastPath (A.denoteExpr e) → WhnfCoreFragment A e
  | mdata {e : UInt32} {innV : VExpr} :
      A.exprValid e → A.denoteExpr e = .mdata innV → WhnfFastPath innV → WhnfCoreFragment A e
  | beta {e : UInt32} {nm : VName} {domV bdV argV : VExpr} {bi : UInt32} :
      A.exprValid e → A.denoteExpr e = .app (.lam nm domV bdV bi) argV →
      0x3A000000 ≤ (g 9).toNat → (g 9).toNat < 0x3AFFFFF0 →
      ((bdV.looseBVarRange = 0 ∧ WhnfFastPath bdV) ∨ (bdV = .bvar 0 ∧ WhnfFastPath argV)) →
      WhnfCoreFragment A e
  | zeta {e : UInt32} {nm : VName} {tyV valV bdV : VExpr} :
      A.exprValid e → A.denoteExpr e = .letE nm tyV valV bdV →
      ((bdV.looseBVarRange = 0 ∧ WhnfFastPath bdV) ∨ (bdV = .bvar 0 ∧ WhnfFastPath valV)) →
      WhnfCoreFragment A e

/-- **Flagship Zero-Contract `$whnf_core` (func 184) Soundness**:
    Executing real extracted Wasm32 `$whnf_core` (`rawBody_whnf_core` → 2,798-byte
    `rawBody_whnf_eval`) on any `WhnfCoreFragment` expression (Fast-Path, MData, Beta, Zeta)
    preserves `ArenaValid` identically (`g' = g`, `memAgreeOn` on all core/sort/infer/lctx regions)
    AND proves `Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr w)`! -/
theorem whnf_core_sound {envM : ModuleEnv} (H : WhnfCoreEnv envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e w : UInt32}
    (hfrag : WhnfCoreFragment A e)
    (hExec : byteExecRaw envM f rawBody_whnf_core [e] g m = some ([w], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid w ∧
    Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr w) := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := Proofs.ByteSteps.byteExecRaw_inv decode_whnf_core hExec
  unfold whnfCoreInstrs at hev
  obtain ⟨_, _, hev⟩ := Proofs.ByteSteps.step_localGet hev
  obtain ⟨fc0, _, hev⟩ := Proofs.ByteSteps.step_i32Const hev
  have hl0 : initLocals [e] 0 = e := rfl
  rw [hl0] at hev
  have ⟨body, hdec⟩ : ∃ body, Decode.decodeBody rawBody_whnf_eval = some body := by
    cases h : Decode.decodeBody rawBody_whnf_eval with
    | some b => exact ⟨b, rfl⟩
    | none =>
      exfalso
      cases fc0 with
      | zero => simp [byteEvalInstrs] at hev
      | succ f1 =>
        cases f1 with
        | zero => simp [byteEvalInstrs, byteEvalInstr] at hev
        | succ f2 => simp [byteEvalInstrs, byteEvalInstr, H.h183, h] at hev
  obtain ⟨fc, _, args, _, resSt, ret, cc1, _, _, hp, _, hc, ht, hevNil⟩ :=
    Proofs.ByteSteps.step_call H.h183 hdec hev
  simp only [popArgs, Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨hargs, hcs⟩ := hp; rw [← hargs] at hc; rw [← hcs] at hevNil
  obtain ⟨_, rfl⟩ := Proofs.ByteSteps.step_nil hevNil
  have ⟨r0, hr0⟩ : ∃ r0, ret = [r0] := by
    cases hstkR : resSt.stack with
    | nil => simp [takeResults, hstkR] at ht
    | cons x xs => simp [takeResults, hstkR] at ht; exact ⟨x, ht.symm⟩
  subst hr0
  simp only [List.append_nil, List.cons.injEq, and_true] at hstk
  subst hstk; subst hg'; subst hm'
  simp only [List.nil_append, List.cons_append] at hc
  cases hfrag with
  | fast heV hfast =>
    have hpost := (whnf_eval_fast_triple H.h123 A heV hfast hdec).partial_sound rfl hc
    obtain ⟨_, hstk1, hg1, hm1⟩ := hpost
    rw [hstk1] at ht; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at ht
    subst ht
    exact ⟨hg1, by rw [hm1]; exact fun _ _ _ => rfl, by rw [hm1]; exact fun _ _ _ => rfl,
      by rw [hg1, hm1]; exact ⟨A, rfl, rfl, rfl, rfl⟩, heV, Spec.IsDefEq.refl _⟩
  | mdata heV heD hinnFast =>
    have hpost := (whnf_eval_mdata_triple H A heV heD hinnFast hdec).partial_sound rfl hc
    obtain ⟨_, hstk1, hg1, hm1, hwV, hdeq⟩ := hpost
    rw [hstk1] at ht; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at ht
    subst ht
    exact ⟨hg1, by rw [hm1]; exact fun _ _ _ => rfl, by rw [hm1]; exact fun _ _ _ => rfl,
      by rw [hg1, hm1]; exact ⟨A, rfl, rfl, rfl, rfl⟩, hwV, hdeq⟩
  | beta heV heD hSpaLo hSpaHi hBodyCase =>
    have hpost := (whnf_eval_beta_triple H A heV heD hSpaLo hSpaHi hBodyCase hdec).partial_sound rfl hc
    obtain ⟨_, hstk1, hg1, hsz1, hmem1, hwV, hdeq⟩ := hpost
    rw [hstk1] at ht; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at ht
    subst ht
    have ⟨hcore, hsort, _, _, _⟩ := memAgreeOn_of_scratch hmem1
    exact ⟨hg1, fun a h1 h2 => hcore a h1 (by omega), hsort,
      ⟨ArenaValid.of_whnf_scratch_mod A hsz1 hmem1 (fun i _ _ _ _ => by rw [hg1]), rfl, rfl, rfl, rfl⟩,
      hwV, hdeq⟩
  | zeta heV heD hBodyCase =>
    have hpost := (whnf_eval_zeta_triple H A heV heD hBodyCase hdec).partial_sound rfl hc
    obtain ⟨_, hstk1, hg1, hsz1, hmem1, hwV, hdeq⟩ := hpost
    rw [hstk1] at ht; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at ht
    subst ht
    have ⟨hcore, hsort, _, _, _⟩ := memAgreeOn_of_scratch hmem1
    exact ⟨hg1, fun a h1 h2 => hcore a h1 (by omega), hsort,
      ⟨ArenaValid.of_whnf_scratch_mod A hsz1 hmem1 (fun i _ _ _ _ => by rw [hg1]), rfl, rfl, rfl, rfl⟩,
      hwV, hdeq⟩

end Proofs.WhnfDefEqSound
