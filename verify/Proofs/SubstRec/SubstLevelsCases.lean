import Proofs.SubstRec.SubstLevelsHelpers

/-!
  `Proofs.SubstRec.SubstLevelsCases` — **E1 Closure (Part 3): All Compound & Leaf Branch
  Lemmas (`Const`, `App`, `Lam`/`ForallE`, `LetE`, `Proj`, `MData`, Leaf) for `spec_89`**.
-/

namespace Proofs.SubstRec

open Wasm Wasm.VCG Wasm.Hoare Spec Generated.All Generated.Vertical Proofs.VerticalCore

/-- Type of the structural induction hypothesis for `$expr_subst_levels_rec` (`spec_89`). -/
abbrev SlRecIH (env : ModuleEnv) (envV : VEnv) (lctx : VLctx)
    (paramsOff argsOff len : UInt32) (lparams : List VName) (lvls : List VLevel)
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    (epoch : UInt32) (bound : Nat) : Prop :=
  ∀ {m g} (A : ArenaValid m g envV lctx) (e : UInt32),
    sizeOf (A.denoteExpr e) ≤ bound →
    C.inv A →
    SubstCacheValid A epoch (fun ex _ => ex.substLevels lparams lvls) →
    A.exprValid e →
    WasmTriple env
      (fun st => st = ⟨initLocals [e, paramsOff, argsOff, len, epoch], g, m, []⟩)
      slRecInstrs
      (SlRecPost env paramsOff argsOff len lparams lvls C A e epoch)

/-- Helper: step a guarded child call (`if expr_get_has_lp ch == 0 then ch else rec ch`) into `rDst`. -/
theorem wp_sl_child_lp {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {paramsOff argsOff len : UInt32} {lparams : List VName} {lvls : List VLevel}
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    (hEnv89 : env fid_expr_subst_levels_rec = some spec_89)
    {epoch : UInt32} {bound : Nat} (ih : SlRecIH env envV lctx paramsOff argsOff len lparams lvls C epoch bound)
    {m g} (A : ArenaValid m g envV lctx) (ch : UInt32) (rCh rDst : Nat)
    (loc : Nat → UInt32) (tail : List Instr) {Q}
    (hlCh : loc rCh = ch) (hl1 : loc 1 = paramsOff) (hl2 : loc 2 = argsOff)
    (hl3 : loc 3 = len) (hl4 : loc 4 = epoch)
    (hBnd : sizeOf (A.denoteExpr ch) ≤ bound) (hInv : C.inv A)
    (hSC : SubstCacheValid A epoch (fun ex _ => ex.substLevels lparams lvls))
    (hchV : A.exprValid ch)
    (hCont : ∀ (res : UInt32) {m' g'} (A' : ArenaValid m' g' envV lctx),
      C.inv A' → ArenaExt A A' →
      SubstCacheValid A' epoch (fun ex _ => ex.substLevels lparams lvls) →
      A'.exprValid res → A'.denoteExpr res = (A.denoteExpr ch).substLevels lparams lvls →
      WasmWP env tail ⟨setAt loc rDst res, g', m', []⟩ Q) :
    WasmWP env
      (.localGet rCh :: .call fid_expr_get_has_lp :: .i32Eqz ::
       .ifElse .empty [.localGet rCh, .localSet rDst]
         [.localGet rCh, .localGet 1, .localGet 2, .localGet 3, .localGet 4,
          .call fid_expr_subst_levels_rec, .localSet rDst] :: tail)
      ⟨loc, g, m, []⟩ Q := by
  apply wp_localGet
  obtain ⟨fLp, fbLp, hEnvLp, hDecLp, hNpLp, hNrLp, hTrLp⟩ := C.get_has_lp_call A ch hchV
  have hpopLp : popArgs fLp.numParams [loc rCh] = some ([ch], []) := by rw [hNpLp, hlCh]; rfl
  refine wp_call hEnvLp hDecLp hpopLp (hTrLp _ rfl) ?_
  rintro stLp ⟨hsLp, hgLp, hmLp⟩
  refine ⟨[if (A.denoteExpr ch).hasLevelParam then 1 else 0], by simp [hNrLp, hsLp, takeResults], ?_⟩
  rw [hgLp, hmLp]; apply wp_i32Eqz
  cases hlp : (A.denoteExpr ch).hasLevelParam with
  | false =>
    apply wp_ifElse_true (by decide)
    apply wp_localGet; apply wp_localSet; apply wp_nil; dsimp only; rw [hlCh]
    exact hCont ch A hInv (ArenaExt.refl A) hSC hchV (VExpr.substLevels_of_no_lp lparams lvls _ hlp).symm
  | true =>
    apply wp_ifElse_false (by decide)
    apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
    have hpop89 : popArgs spec_89.numParams [loc 4, loc 3, loc 2, loc 1, loc rCh] =
        some ([ch, paramsOff, argsOff, len, epoch], []) := by
      rw [hlCh, hl1, hl2, hl3, hl4]; rfl
    refine wp_call hEnv89 decode_spec_89 hpop89 (ih A ch hBnd hInv hSC hchV _ rfl) ?_
    rintro st1 ⟨res, hs1, A1, hInv1, hExt1, hSC1, hresV, hresD⟩
    refine ⟨[res], by rw [hs1]; rfl, ?_⟩
    apply wp_localSet; apply wp_nil; dsimp only
    exact hCont res A1 hInv1 hExt1 hSC1 hresV hresD

/-- Helper: step a direct recursive child call (`rec ch`) into `rDst`. -/
theorem wp_sl_child_rec {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {paramsOff argsOff len : UInt32} {lparams : List VName} {lvls : List VLevel}
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    (hEnv89 : env fid_expr_subst_levels_rec = some spec_89)
    {epoch : UInt32} {bound : Nat} (ih : SlRecIH env envV lctx paramsOff argsOff len lparams lvls C epoch bound)
    {m g} (A : ArenaValid m g envV lctx) (ch : UInt32) (rCh rDst : Nat)
    (loc : Nat → UInt32) (tail : List Instr) {Q}
    (hlCh : loc rCh = ch) (hl1 : loc 1 = paramsOff) (hl2 : loc 2 = argsOff)
    (hl3 : loc 3 = len) (hl4 : loc 4 = epoch)
    (hBnd : sizeOf (A.denoteExpr ch) ≤ bound) (hInv : C.inv A)
    (hSC : SubstCacheValid A epoch (fun ex _ => ex.substLevels lparams lvls))
    (hchV : A.exprValid ch)
    (hCont : ∀ (res : UInt32) {m' g'} (A' : ArenaValid m' g' envV lctx),
      C.inv A' → ArenaExt A A' →
      SubstCacheValid A' epoch (fun ex _ => ex.substLevels lparams lvls) →
      A'.exprValid res → A'.denoteExpr res = (A.denoteExpr ch).substLevels lparams lvls →
      WasmWP env tail ⟨setAt loc rDst res, g', m', []⟩ Q) :
    WasmWP env
      (.localGet rCh :: .localGet 1 :: .localGet 2 :: .localGet 3 :: .localGet 4 ::
       .call fid_expr_subst_levels_rec :: .localSet rDst :: tail)
      ⟨loc, g, m, []⟩ Q := by
  apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
  have hpop89 : popArgs spec_89.numParams [loc 4, loc 3, loc 2, loc 1, loc rCh] =
      some ([ch, paramsOff, argsOff, len, epoch], []) := by
    rw [hlCh, hl1, hl2, hl3, hl4]; rfl
  refine wp_call hEnv89 decode_spec_89 hpop89 (ih A ch hBnd hInv hSC hchV _ rfl) ?_
  rintro st1 ⟨res, hs1, A1, hInv1, hExt1, hSC1, hresV, hresD⟩
  refine ⟨[res], by rw [hs1]; rfl, ?_⟩
  apply wp_localSet
  exact hCont res A1 hInv1 hExt1 hSC1 hresV hresD

theorem exprAddr_off_bnd_sl {m : ByteMem} {e : UInt32}
    (hmem : Kernel.memSizeBytes ≤ m.sizeBytes) (he : e.toNat < exprMaxEntries)
    (off : UInt32) (hoff : off.toNat ≤ 28) :
    (exprAddr e).toNat + off.toNat < 2 ^ 32 ∧ (exprAddr e).toNat + off.toNat + 4 ≤ m.sizeBytes := by
  have ha := exprAddr_toNat e he; unfold exprMaxEntries Kernel.memSizeBytes at *; omega

/-- Helper: skip a non-matching tag-equality `ifElse` guard. -/
theorem wp_sl_skip_tag {env : ModuleEnv} {loc : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem}
    {tag cval : UInt32} {tb tail : List Instr} {Q}
    (hl6 : loc 6 = tag) (hne : tag ≠ cval)
    (hTail : WasmWP env tail ⟨loc, g, m, []⟩ Q) :
    WasmWP env (.localGet 6 :: .i32Const cval :: .i32Eq :: .ifElse .empty tb [] :: tail) ⟨loc, g, m, []⟩ Q := by
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by rw [hl6, beq_eq_false_iff_ne.mpr hne]; simp [boolToU32])
  apply wp_nil; exact hTail

/-- Helper: skip the `tag == 5 ∨ tag == 6` `ifElse` guard. -/
theorem wp_sl_skip_lam_forall {env : ModuleEnv} {loc : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem}
    {tag : UInt32} {tb tail : List Instr} {Q}
    (hl6 : loc 6 = tag) (hne5 : tag ≠ 5) (hne6 : tag ≠ 6)
    (hTail : WasmWP env tail ⟨loc, g, m, []⟩ Q) :
    WasmWP env (.localGet 6 :: .i32Const 5 :: .i32Eq :: .localGet 6 :: .i32Const 6 :: .i32Eq :: .i32Or ::
      .ifElse .empty tb [] :: tail) ⟨loc, g, m, []⟩ Q := by
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32Or
  apply wp_ifElse_false (by rw [hl6, beq_eq_false_iff_ne.mpr hne5, beq_eq_false_iff_ne.mpr hne6]; simp [boolToU32])
  apply wp_nil; exact hTail

/-- Block postcondition inside `.block .empty slRecBlock` that chains directly into `wp_sl_cache_put`. -/
abbrev SlBlockPost {m g envV lctx} (env : ModuleEnv) (paramsOff argsOff len : UInt32)
    (lparams : List VName) (lvls : List VLevel)
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    (A : ArenaValid m g envV lctx) (e epoch : UInt32) : Control → ByteState → Prop :=
  fun c st1 =>
    match c with
    | .normal | .br 0 =>
      WasmWP env
        [.localGet 7, .localGet 0, .i32Store 2 0, .localGet 7, .i32Const 0, .i32Store 2 4,
         .localGet 7, .localGet 8, .i32Store 2 8, .localGet 7, .localGet 4, .i32Store 2 12, .localGet 8]
        st1 (SlRecPost env paramsOff argsOff len lparams lvls C A e epoch)
    | .br (d + 1) => SlRecPost env paramsOff argsOff len lparams lvls C A e epoch (.br d) st1
    | .ret => SlRecPost env paramsOff argsOff len lparams lvls C A e epoch .ret st1

/-- Case 1: `App` (tag 4). -/
theorem sl_case_app {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {paramsOff argsOff len : UInt32} {lparams : List VName} {lvls : List VLevel}
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    (hEnv89 : env fid_expr_subst_levels_rec = some spec_89)
    {m g} (A : ArenaValid m g envV lctx) (e epoch : UInt32) (loc : Nat → UInt32)
    (hl0 : loc 0 = e) (hl1 : loc 1 = paramsOff) (hl2 : loc 2 = argsOff) (hl3 : loc 3 = len)
    (hl4 : loc 4 = epoch) (hl5 : loc 5 = exprAddr e) (hl6 : loc 6 = m.read32 (exprAddr e))
    (hl7 : loc 7 = slCacheAddr e)
    {fnV argV : VExpr} {bound : Nat}
    (hDen : A.denoteExpr e = .app fnV argV) (hBnd : sizeOf (A.denoteExpr e) ≤ bound + 1)
    (hInv : C.inv A) (hSC : SubstCacheValid A epoch (fun ex _ => ex.substLevels lparams lvls))
    (heV : A.exprValid e)
    (ih : SlRecIH env envV lctx paramsOff argsOff len lparams lvls C epoch bound) :
    WasmWP env slRecBlock ⟨loc, g, m, []⟩ (SlBlockPost env paramsOff argsOff len lparams lvls C A e epoch) := by
  have hns := A.expr_node_spec e heV; simp only [hDen] at hns
  have heLt := A.expr_valid_lt e heV; have hMem := A.mem_size
  have hB4 := exprAddr_off_bnd_sl hMem heLt 4 (by decide)
  have hB8 := exprAddr_off_bnd_sl hMem heLt 8 (by decide)
  unfold slRecBlock
  apply wp_sl_skip_tag hl6 (by rw [hns.1]; decide)
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_true (by rw [hl6, hns.1]; simp [boolToU32])
  apply wp_localGet; apply Wasm.VCG.wp_i32Load_add (by rw [hl5]; exact hB4.1) (by rw [hl5]; exact hB4.2); apply wp_localSet
  apply wp_localGet; apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact hB8.1) (by simp [setAt, hl5]; exact hB8.2); apply wp_localSet
  let fn := m.read32 (exprAddr e + 4); let arg := m.read32 (exprAddr e + 8)
  have hFnSz : sizeOf (A.denoteExpr fn) ≤ bound := by rw [hns.2.2.1]; rw [hDen] at hBnd; simp at hBnd; omega
  have hArgSz : sizeOf (A.denoteExpr arg) ≤ bound := by rw [hns.2.2.2.2]; rw [hDen] at hBnd; simp at hBnd; omega
  apply wp_sl_child_lp C hEnv89 ih A fn 9 13 _ _ (by simp [setAt, hl5, fn]) (by simp [setAt, hl1])
    (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4]) hFnSz hInv hSC hns.2.1
  intro r1 m1 g1 A1 hInv1 hExt1 hSC1 hr1V hr1D
  have hArgV1 := (hExt1.1 arg hns.2.2.2.1).1
  have hArgSz1 : sizeOf (A1.denoteExpr arg) ≤ bound := by rw [(hExt1.1 arg hns.2.2.2.1).2]; exact hArgSz
  apply wp_sl_child_lp C hEnv89 ih A1 arg 10 14 _ _ (by simp [setAt, hl5, arg]) (by simp [setAt, hl1])
    (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4]) hArgSz1 hInv1 hSC1 hArgV1
  intro r2 m2 g2 A2 hInv2 hExt2 hSC2 hr2V hr2D
  apply wp_localGet; apply wp_localGet; apply wp_i32Eq
  apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_i32And
  by_cases hUnch : r1 = fn ∧ r2 = arg
  · apply wp_ifElse_true (by simp [setAt, hl5, fn, arg, hUnch.1, hUnch.2, boolToU32])
    apply wp_localGet; apply wp_localSet; apply wp_nil; dsimp only; apply wp_br
    exact wp_sl_cache_put C A A2 e e epoch _ (by simp [setAt, hl0]) (by simp [setAt, hl4])
      (by simp [setAt, hl7]) (by simp [setAt, hl0]) hInv2 (hExt1.trans hExt2) hSC2 heV
      ((hExt1.trans hExt2).1 e heV).1 (by
        rw [((hExt1.trans hExt2).1 e heV).2, hDen, VExpr.substLevels, ← hns.2.2.1, ← hns.2.2.2.2]
        rw [← (hExt1.1 arg hns.2.2.2.1).2, ← hr2D, hUnch.2, (hExt2.1 arg hArgV1).2, (hExt1.1 arg hns.2.2.2.1).2]
        rw [← hr1D, hUnch.1, (hExt1.1 fn hns.2.1).2])
  · have hCondF : (boolToU32 (r1 == fn) &&& boolToU32 (r2 == arg)) = 0 := by
      by_cases h1 : r1 = fn
      · have h2 : r2 ≠ arg := fun h => hUnch ⟨h1, h⟩
        simp [h1, beq_eq_false_iff_ne.mpr h2, boolToU32]
      · simp [beq_eq_false_iff_ne.mpr h1, boolToU32]
    apply wp_ifElse_false (by simp [setAt, hl5]; exact hCondF)
    apply wp_localGet; apply wp_localGet
    obtain ⟨fA, fbA, hEnvA, hDecA, hNpA, hNrA, hTrA⟩ := C.mk_app_call A2 r1 r2 hInv2 (hExt2.1 r1 hr1V).1 hr2V
    refine wp_call hEnvA hDecA (by simp [hNpA, popArgs, setAt] : popArgs fA.numParams _ = some ([r1, r2], [])) (hTrA _ rfl) ?_
    rintro stA ⟨res, hsA, A3, hInv3, hExt3, hAg3, hresV, hresD⟩
    refine ⟨[res], by simp [hNrA, hsA, takeResults], ?_⟩
    apply wp_localSet; apply wp_nil; dsimp only; apply wp_br
    have hSC3 := substCacheValid_of_sl_ext C hInv2 hInv3 hExt3 hAg3 hSC2
    exact wp_sl_cache_put C A A3 e res epoch _ (by simp [setAt, hl0]) (by simp [setAt, hl4])
      (by simp [setAt, hl7]) (by simp [setAt]) hInv3 ((hExt1.trans hExt2).trans hExt3) hSC3 heV hresV (by
        rw [hresD, (hExt2.1 r1 hr1V).2, hr1D, hr2D, (hExt1.1 arg hns.2.2.2.1).2,
            hDen, VExpr.substLevels, hns.2.2.1, hns.2.2.2.2])

/-- Case 2: `Lam` (tag 5) & `ForallE` (tag 6). -/
theorem sl_case_lam_forall {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {paramsOff argsOff len : UInt32} {lparams : List VName} {lvls : List VLevel}
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    (hEnv89 : env fid_expr_subst_levels_rec = some spec_89)
    {m g} (A : ArenaValid m g envV lctx) (e epoch : UInt32) (loc : Nat → UInt32)
    (hl0 : loc 0 = e) (hl1 : loc 1 = paramsOff) (hl2 : loc 2 = argsOff) (hl3 : loc 3 = len)
    (hl4 : loc 4 = epoch) (hl5 : loc 5 = exprAddr e) (hl6 : loc 6 = m.read32 (exprAddr e))
    (hl7 : loc 7 = slCacheAddr e)
    {nm bi : UInt32} {domV bdV : VExpr} {bound : Nat} {isForall : Bool}
    (hDen : A.denoteExpr e = if isForall then .forallE nm domV bdV bi else .lam nm domV bdV bi)
    (hBnd : sizeOf (A.denoteExpr e) ≤ bound + 1)
    (hInv : C.inv A) (hSC : SubstCacheValid A epoch (fun ex _ => ex.substLevels lparams lvls))
    (heV : A.exprValid e)
    (ih : SlRecIH env envV lctx paramsOff argsOff len lparams lvls C epoch bound) :
    WasmWP env slRecBlock ⟨loc, g, m, []⟩ (SlBlockPost env paramsOff argsOff len lparams lvls C A e epoch) := by
  have hns := A.expr_node_spec e heV
  have heLt := A.expr_valid_lt e heV; have hMem := A.mem_size
  have hB4 := exprAddr_off_bnd_sl hMem heLt 4 (by decide)
  have hB8 := exprAddr_off_bnd_sl hMem heLt 8 (by decide)
  have hB12 := exprAddr_off_bnd_sl hMem heLt 12 (by decide)
  have hB16 := exprAddr_off_bnd_sl hMem heLt 16 (by decide)
  have hFields : (m.read32 (exprAddr e) = if isForall then 6 else 5) ∧
      m.read32 (exprAddr e + 4) = nm ∧ A.exprValid (m.read32 (exprAddr e + 8)) ∧
      A.denoteExpr (m.read32 (exprAddr e + 8)) = domV ∧ A.exprValid (m.read32 (exprAddr e + 12)) ∧
      A.denoteExpr (m.read32 (exprAddr e + 12)) = bdV ∧ m.read32 (exprAddr e + 16) = bi := by
    cases isForall <;> simp only [Bool.false_eq_true, ↓reduceIte, hDen] at hns ⊢ <;> exact hns
  unfold slRecBlock
  apply wp_sl_skip_tag hl6 (by cases isForall <;> rw [hFields.1] <;> decide)
  apply wp_sl_skip_tag hl6 (by cases isForall <;> rw [hFields.1] <;> decide)
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32Or
  apply wp_ifElse_true (by cases isForall <;> simp [hl6, hFields.1, boolToU32])
  apply wp_localGet; apply Wasm.VCG.wp_i32Load_add (by rw [hl5]; exact hB8.1) (by rw [hl5]; exact hB8.2); apply wp_localSet
  apply wp_localGet; apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact hB12.1) (by simp [setAt, hl5]; exact hB12.2); apply wp_localSet
  let dom := m.read32 (exprAddr e + 8); let bd := m.read32 (exprAddr e + 12)
  have hDomSz : sizeOf (A.denoteExpr dom) ≤ bound := by
    rw [hFields.2.2.2.1]; rw [hDen] at hBnd; cases isForall <;> simp at hBnd <;> omega
  have hBdSz : sizeOf (A.denoteExpr bd) ≤ bound := by
    rw [hFields.2.2.2.2.2.1]; rw [hDen] at hBnd; cases isForall <;> simp at hBnd <;> omega
  apply wp_sl_child_lp C hEnv89 ih A dom 10 13 _ _ (by simp [setAt, hl5, dom]) (by simp [setAt, hl1])
    (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4]) hDomSz hInv hSC hFields.2.2.1
  intro r1 m1 g1 A1 hInv1 hExt1 hSC1 hr1V hr1D
  have hBdV1 := (hExt1.1 bd hFields.2.2.2.2.1).1
  have hBdSz1 : sizeOf (A1.denoteExpr bd) ≤ bound := by rw [(hExt1.1 bd hFields.2.2.2.2.1).2]; exact hBdSz
  apply wp_sl_child_lp C hEnv89 ih A1 bd 11 14 _ _ (by simp [setAt, hl5, bd]) (by simp [setAt, hl1])
    (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4]) hBdSz1 hInv1 hSC1 hBdV1
  intro r2 m2 g2 A2 hInv2 hExt2 hSC2 hr2V hr2D
  apply wp_localGet; apply wp_localGet; apply wp_i32Eq
  apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_i32And
  by_cases hUnch : r1 = dom ∧ r2 = bd
  · apply wp_ifElse_true (by simp [setAt, hl5, dom, bd, hUnch.1, hUnch.2, boolToU32])
    apply wp_localGet; apply wp_localSet; apply wp_nil; dsimp only; apply wp_br
    exact wp_sl_cache_put C A A2 e e epoch _ (by simp [setAt, hl0]) (by simp [setAt, hl4])
      (by simp [setAt, hl7]) (by simp [setAt, hl0]) hInv2 (hExt1.trans hExt2) hSC2 heV
      ((hExt1.trans hExt2).1 e heV).1 (by
        have hr1Eq : domV.substLevels lparams lvls = domV := by
          rw [← hFields.2.2.2.1, ← hr1D, hUnch.1, (hExt1.1 dom hFields.2.2.1).2]
        have hr2Eq : bdV.substLevels lparams lvls = bdV := by
          rw [← hFields.2.2.2.2.2.1, ← (hExt1.1 bd hFields.2.2.2.2.1).2, ← hr2D, hUnch.2,
              (hExt2.1 bd hBdV1).2, (hExt1.1 bd hFields.2.2.2.2.1).2]
        rw [((hExt1.trans hExt2).1 e heV).2, hDen]
        cases isForall <;> simp [VExpr.substLevels, hr1Eq, hr2Eq])
  · have hCondF : (boolToU32 (r1 == dom) &&& boolToU32 (r2 == bd)) = 0 := by
      by_cases h1 : r1 = dom
      · have h2 : r2 ≠ bd := fun h => hUnch ⟨h1, h⟩; simp [h1, beq_eq_false_iff_ne.mpr h2, boolToU32]
      · simp [beq_eq_false_iff_ne.mpr h1, boolToU32]
    apply wp_ifElse_false (by simp [setAt, hl5]; exact hCondF)
    have hMem2 := A2.mem_size
    have hB4_2 := exprAddr_off_bnd_sl hMem2 heLt 4 (by decide)
    have hB16_2 := exprAddr_off_bnd_sl hMem2 heLt 16 (by decide)
    have hns2 := A2.expr_node_spec e ((hExt1.trans hExt2).1 e heV).1
    have hDen2 : A2.denoteExpr e = if isForall then .forallE nm domV bdV bi else .lam nm domV bdV bi := by
      rw [((hExt1.trans hExt2).1 e heV).2, hDen]
    have hNm2 : m2.read32 (exprAddr e + 4) = nm ∧ m2.read32 (exprAddr e + 16) = bi := by
      cases isForall <;> simp only [Bool.false_eq_true, ↓reduceIte, hDen2] at hns2 <;> exact ⟨hns2.2.1, hns2.2.2.2.2.2.2⟩
    apply wp_localGet; apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact hB4_2.1) (by simp [setAt, hl5]; exact hB4_2.2); apply wp_localSet
    apply wp_localGet; apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact hB16_2.1) (by simp [setAt, hl5]; exact hB16_2.2); apply wp_localSet
    apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
    cases isForall with
    | false =>
      apply wp_ifElse_true (by simp [setAt, hl6, hFields.1, boolToU32])
      apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
      obtain ⟨fL, fbL, hEnvL, hDecL, hNpL, hNrL, hTrL⟩ := C.mk_lam_call A2 nm r1 r2 bi hInv2 (hExt2.1 r1 hr1V).1 hr2V
      refine wp_call hEnvL hDecL (by simp [hNpL, popArgs, setAt, hl5, hNm2.1, hNm2.2] : popArgs fL.numParams _ = some ([nm, r1, r2, bi], [])) (hTrL _ rfl) ?_
      rintro stL ⟨res, hsL, A3, hInv3, hExt3, hAg3, hresV, hresD⟩
      refine ⟨[res], by simp [hNrL, hsL, takeResults], ?_⟩
      apply wp_localSet; apply wp_nil; dsimp only; apply wp_nil; dsimp only; apply wp_br
      have hSC3 := substCacheValid_of_sl_ext C hInv2 hInv3 hExt3 hAg3 hSC2
      exact wp_sl_cache_put C A A3 e res epoch _ (by simp [setAt, hl0]) (by simp [setAt, hl4])
        (by simp [setAt, hl7]) (by simp [setAt]) hInv3 ((hExt1.trans hExt2).trans hExt3) hSC3 heV hresV (by
          rw [hresD, (hExt2.1 r1 hr1V).2, hr1D, hr2D, (hExt1.1 bd hFields.2.2.2.2.1).2, hDen]
          simp only [Bool.false_eq_true, ↓reduceIte, VExpr.substLevels]
          dsimp only [dom, bd]; rw [hFields.2.2.2.1, hFields.2.2.2.2.2.1])
    | true =>
      apply wp_ifElse_false (by simp [setAt, hl6, hFields.1, boolToU32])
      apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
      obtain ⟨fF, fbF, hEnvF, hDecF, hNpF, hNrF, hTrF⟩ := C.mk_forall_call A2 nm r1 r2 bi hInv2 (hExt2.1 r1 hr1V).1 hr2V
      refine wp_call hEnvF hDecF (by simp [hNpF, popArgs, setAt, hl5, hNm2.1, hNm2.2] : popArgs fF.numParams _ = some ([nm, r1, r2, bi], [])) (hTrF _ rfl) ?_
      rintro stF ⟨res, hsF, A3, hInv3, hExt3, hAg3, hresV, hresD⟩
      refine ⟨[res], by simp [hNrF, hsF, takeResults], ?_⟩
      apply wp_localSet; apply wp_nil; dsimp only; apply wp_nil; dsimp only; apply wp_br
      have hSC3 := substCacheValid_of_sl_ext C hInv2 hInv3 hExt3 hAg3 hSC2
      exact wp_sl_cache_put C A A3 e res epoch _ (by simp [setAt, hl0]) (by simp [setAt, hl4])
        (by simp [setAt, hl7]) (by simp [setAt]) hInv3 ((hExt1.trans hExt2).trans hExt3) hSC3 heV hresV (by
          rw [hresD, (hExt2.1 r1 hr1V).2, hr1D, hr2D, (hExt1.1 bd hFields.2.2.2.2.1).2, hDen]
          simp only [↓reduceIte, VExpr.substLevels]
          dsimp only [dom, bd]; rw [hFields.2.2.2.1, hFields.2.2.2.2.2.1])

end Proofs.SubstRec
