import Proofs.SubstRec.SubstLevelsDecode

/-!
  `Proofs.SubstRec.SubstLevelsHelpers` — **E1 Closure (Part 2): L2 Subst Cache Store,
  Prefix Stepping (`has_lp == 0`, `Sort`, Cache Hit), and Child Call Helpers for `spec_89`**.
-/

namespace Proofs.SubstRec

open Wasm Wasm.VCG Wasm.Hoare Spec Generated.All Generated.Vertical Proofs.VerticalCore

/-- L2 Subst Cache slot index for `$expr_subst_levels_rec`: `(e * 0x9E3779B1) >>> 20`. -/
def slCacheSlot (e : UInt32) : Nat :=
  ((e * 0x9E3779B1) >>> 20).toNat

theorem slCacheSlot_lt (e : UInt32) : slCacheSlot e < 4096 := by
  unfold slCacheSlot
  rw [UInt32.toNat_shiftRight]
  have h20 : (20 : UInt32).toNat % 32 = 20 := by decide
  rw [h20, Nat.shiftRight_eq_div_pow]
  have hlt : (e * 0x9E3779B1).toNat < 2 ^ 32 := (e * 0x9E3779B1).toBitVec.isLt
  omega

/-- L2 Subst Cache address for `$expr_subst_levels_rec`: `0x38000000 + (slCacheSlot e) * 16`. -/
def slCacheAddr (e : UInt32) : UInt32 :=
  (0x38000000 : UInt32) + (((e * 0x9E3779B1) >>> 20) <<< 4)

theorem slCacheAddr_eq (e : UInt32) :
    slCacheAddr e = (0x38000000 : UInt32) + UInt32.ofNat (slCacheSlot e * 16) := by
  unfold slCacheAddr slCacheSlot; congr 1
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have hlt := slCacheSlot_lt e; unfold slCacheSlot at hlt
  change (((e * 0x9E3779B1) >>> 20) <<< 4).toNat = (UInt32.ofNat (((e * 0x9E3779B1) >>> 20).toNat * 16)).toNat
  rw [UInt32.toNat_shiftLeft, show (4 : UInt32).toNat % 32 = 4 by decide, Nat.shiftLeft_eq]
  have hr : (UInt32.ofNat (((e * 0x9E3779B1) >>> 20).toNat * 16)).toNat = ((e * 0x9E3779B1) >>> 20).toNat * 16 := by
    simp only [UInt32.toNat_ofNat']; omega
  rw [hr, Nat.mod_eq_of_lt (by omega)]

theorem slCacheAddr_toNat (e : UInt32) :
    (slCacheAddr e).toNat = 0x38000000 + slCacheSlot e * 16 := by
  rw [slCacheAddr_eq, UInt32.toNat_add]
  have hlt := slCacheSlot_lt e
  have hb : (0x38000000 : UInt32).toNat = 0x38000000 := by decide
  have hs : (UInt32.ofNat (slCacheSlot e * 16)).toNat = slCacheSlot e * 16 := by
    simp only [UInt32.toNat_ofNat']; omega
  rw [hb, hs, Nat.mod_eq_of_lt (by omega)]

/-- Postcondition of `$expr_subst_levels_rec` (`spec_89`). -/
def SlRecPost {m g envV lctx} (env : ModuleEnv) (paramsOff argsOff len : UInt32)
    (lparams : List VName) (lvls : List VLevel)
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    (A : ArenaValid m g envV lctx) (e epoch : UInt32) : Control → ByteState → Prop :=
  FuncPost (fun st' =>
    ∃ res, st'.stack = [res] ∧
    ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
      C.inv A' ∧ ArenaExt A A' ∧
      SubstCacheValid A' epoch (fun ex _ => ex.substLevels lparams lvls) ∧
      A'.exprValid res ∧
      A'.denoteExpr res = (A.denoteExpr e).substLevels lparams lvls)

/-- Execute the 4-word L2 Subst Cache store epilogue of `spec_89` (`[caddr+0..+12]` + `localGet 8`). -/
theorem wp_sl_cache_put {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {paramsOff argsOff len : UInt32} {lparams : List VName} {lvls : List VLevel}
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    {m0 g0 m g} (A0 : ArenaValid m0 g0 envV lctx) (A : ArenaValid m g envV lctx)
    (e res epoch : UInt32) (loc : Nat → UInt32)
    (hl0 : loc 0 = e) (hl4 : loc 4 = epoch) (hl7 : loc 7 = slCacheAddr e) (hl8 : loc 8 = res)
    (hInv : C.inv A) (hExt : ArenaExt A0 A)
    (hSC : SubstCacheValid A epoch (fun ex _ => ex.substLevels lparams lvls))
    (he0 : A0.exprValid e) (hresV : A.exprValid res)
    (hresD : A.denoteExpr res = (A0.denoteExpr e).substLevels lparams lvls) :
    WasmWP env
      [.localGet 7, .localGet 0, .i32Store 2 0,
       .localGet 7, .i32Const 0, .i32Store 2 4,
       .localGet 7, .localGet 8, .i32Store 2 8,
       .localGet 7, .localGet 4, .i32Store 2 12,
       .localGet 8]
      ⟨loc, g, m, []⟩
      (SlRecPost env paramsOff argsOff len lparams lvls C A0 e epoch) := by
  have hAddr := slCacheAddr_toNat e
  have hSlot := slCacheSlot_lt e
  have hMem := A.mem_size
  have hBnd0 : (slCacheAddr e).toNat + 4 ≤ m.sizeBytes := by unfold Kernel.memSizeBytes at hMem; omega
  have hBnd4a : (slCacheAddr e).toNat + 4 < 2 ^ 32 := by omega
  have hBnd4b : (slCacheAddr e).toNat + 8 ≤ m.sizeBytes := by unfold Kernel.memSizeBytes at hMem; omega
  have hBnd8a : (slCacheAddr e).toNat + 8 < 2 ^ 32 := by omega
  have hBnd8b : (slCacheAddr e).toNat + 12 ≤ m.sizeBytes := by unfold Kernel.memSizeBytes at hMem; omega
  have hBnd12a : (slCacheAddr e).toNat + 12 < 2 ^ 32 := by omega
  have hBnd12b : (slCacheAddr e).toNat + 16 ≤ m.sizeBytes := by unfold Kernel.memSizeBytes at hMem; omega
  apply wp_localGet; apply wp_localGet
  apply Wasm.VCG.wp_i32Store0 (by rw [hl7]; exact hBnd0); intro m1 hm1; rw [hl7, hl0] at hm1
  have hs1 := ByteMem.store32_sizeBytes hm1
  apply wp_localGet; apply wp_i32Const
  apply Wasm.VCG.wp_i32Store_add (by rw [hl7]; exact hBnd4a) (by rw [hl7, hs1]; exact hBnd4b); intro m2 hm2; rw [hl7] at hm2
  have hs2 := ByteMem.store32_sizeBytes hm2
  apply wp_localGet; apply wp_localGet
  apply Wasm.VCG.wp_i32Store_add (by rw [hl7]; exact hBnd8a) (by rw [hl7, hs2, hs1]; exact hBnd8b); intro m3 hm3; rw [hl7, hl8] at hm3
  have hs3 := ByteMem.store32_sizeBytes hm3
  apply wp_localGet; apply wp_localGet
  apply Wasm.VCG.wp_i32Store_add (by rw [hl7]; exact hBnd12a) (by rw [hl7, hs3, hs2, hs1]; exact hBnd12b); intro m4 hm4; rw [hl7, hl4] at hm4
  apply wp_localGet; apply wp_nil
  obtain ⟨hsz4, hdisj, hr0, _, hr8, hother⟩ :=
    four_stores_subst_cache hMem hSlot hAddr (slCacheAddr_eq e) hm1 hm2 hm3 hm4
  let A' : ArenaValid m4 g envV lctx := ArenaValid.of_subst_cache_mod A hsz4 hdisj (fun _ _ => rfl)
  have hInv' : C.inv A' := C.inv_of_subst_cache A A' hInv rfl rfl hdisj (fun _ _ => rfl)
  have hSC' : SubstCacheValid A' epoch (fun ex _ => ex.substLevels lparams lvls) := by
    intro s hs; dsimp only; intro hEp hEv
    by_cases hEq : s = slCacheSlot e
    · subst hEq
      have hr0' : m4.read32 ((0x38000000 : UInt32) + UInt32.ofNat (slCacheSlot e * 16)) = e := hr0
      have hr8' : m4.read32 ((0x38000000 : UInt32) + UInt32.ofNat (slCacheSlot e * 16) + 8) = res := hr8
      rw [hr0', hr8']; exact ⟨hresV, by
        change A.denoteExpr res = VExpr.substLevels lparams lvls (A.denoteExpr e)
        rw [hresD, (hExt.1 e he0).2]⟩
    · have h0 := hother s hs hEq 0 (by decide)
      have h8 := hother s hs hEq 8 (by decide)
      have h12 := hother s hs hEq 12 (by decide)
      simp only [UInt32.add_zero] at h0
      rw [h12] at hEp; rw [h0] at hEv ⊢; rw [h8]
      exact hSC s hs hEp hEv
  exact ⟨Or.inl rfl, res, by simp [hl8], A', hInv', hExt, hSC', hresV, hresD⟩

/-- `SubstCacheValid` is preserved when memory agrees on `[0x38000000, 0x38010000)` across `ArenaExt`. -/
theorem substCacheValid_of_sl_ext {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {paramsOff argsOff len : UInt32} {lparams : List VName} {lvls : List VLevel}
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    {m m' g g'} {A : ArenaValid m g envV lctx} {A' : ArenaValid m' g' envV lctx} {epoch : UInt32}
    (hInv : C.inv A) (hInv' : C.inv A') (hExt : ArenaExt A A')
    (hAg : memAgreeOn m m' 0x38000000 0x38010000)
    (hSC : SubstCacheValid A epoch (fun ex _ => ex.substLevels lparams lvls)) :
    SubstCacheValid A' epoch (fun ex _ => ex.substLevels lparams lvls) :=
  SubstCacheValid.of_disjoint_ext hExt hSC hAg
    (fun s hs hEp hEv => C.old_valid_of_cache A A' hInv hInv' hExt epoch s hs hEp hEv)

/-- Isolated helper for the `Sort` (tag 2) fast-path inside `spec_89` (avoids expanding `slRecBlock`). -/
private theorem wp_sl_sort_branch {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {paramsOff argsOff len : UInt32} {lparams : List VName} {lvls : List VLevel}
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    {m g} (A : ArenaValid m g envV lctx) (e epoch : UInt32) (loc : Nat → UInt32)
    (hl0 : loc 0 = e) (hl1 : loc 1 = paramsOff) (hl2 : loc 2 = argsOff) (hl3 : loc 3 = len)
    (hl5 : loc 5 = exprAddr e)
    (hInv : C.inv A) (hSC : SubstCacheValid A epoch (fun ex _ => ex.substLevels lparams lvls))
    (heV : A.exprValid e) (hTag2 : m.read32 (exprAddr e) = 2) :
    WasmWP env
      [.localGet 5, .i32Load 2 4, .localSet 16,
       .localGet 16, .localGet 1, .localGet 2, .localGet 3, .call fid_level_subst, .localSet 17,
       .localGet 17, .localGet 16, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
       .localGet 17, .call fid_expr_mk_sort, .ret]
      ⟨loc, g, m, []⟩
      (fun c st1 =>
        match c with
        | .ret => SlRecPost env paramsOff argsOff len lparams lvls C A e epoch .ret st1
        | _ => False) := by
  have heLt := A.expr_valid_lt e heV
  have hMem := A.mem_size
  have hns := A.expr_node_spec e heV
  cases hDen : A.denoteExpr e with
  | bvar _ | fvar _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ =>
    simp only [hDen] at hns; rw [hns.1] at hTag2; cases hTag2
  | sort uV =>
    simp only [hDen] at hns
    have hBnd4a : (exprAddr e).toNat + 4 < 2 ^ 32 := by
      have ha := exprAddr_toNat e heLt; unfold exprMaxEntries at *; omega
    have hBnd4b : (exprAddr e).toNat + 8 ≤ m.sizeBytes := by
      have ha := exprAddr_toNat e heLt; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
    apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by rw [hl5]; exact hBnd4a) (by rw [hl5]; exact hBnd4b)
    apply wp_localSet
    let lvl := m.read32 (exprAddr e + 4)
    let loc1 := setAt loc 16 (m.read32 (loc 5 + 4))
    have hloc1_16 : loc1 16 = lvl := by simp [loc1, setAt, hl5, lvl]
    have hloc1_1 : loc1 1 = paramsOff := by simp [loc1, setAt, hl1]
    have hloc1_2 : loc1 2 = argsOff := by simp [loc1, setAt, hl2]
    have hloc1_3 : loc1 3 = len := by simp [loc1, setAt, hl3]
    have hloc1_0 : loc1 0 = e := by simp [loc1, setAt, hl0]
    apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
    obtain ⟨fLs, fbLs, hEnvLs, hDecLs, hNpLs, hNrLs, hTrLs⟩ := C.level_subst_call A lvl hInv hns.2.1
    have hpopLs : popArgs fLs.numParams [loc1 3, loc1 2, loc1 1, loc1 16] =
        some ([lvl, paramsOff, argsOff, len], []) := by
      rw [hNpLs, hloc1_16, hloc1_1, hloc1_2, hloc1_3]; rfl
    refine wp_call hEnvLs hDecLs hpopLs (hTrLs _ rfl) ?_
    rintro stLs ⟨nlvl, hsLs, A1, hInv1, hExt1, hAg1, hnlV, hnlD⟩
    refine ⟨[nlvl], by simp [hNrLs, hsLs, takeResults], ?_⟩
    apply wp_localSet
    let loc2 := setAt loc1 17 nlvl
    have hloc2_17 : loc2 17 = nlvl := by simp [loc2, setAt]
    have hloc2_16 : loc2 16 = lvl := by simp [loc2, setAt, hloc1_16]
    have hloc2_0 : loc2 0 = e := by simp [loc2, setAt, hloc1_0]
    apply wp_localGet; apply wp_localGet; apply wp_i32Eq
    by_cases hEqL : nlvl = lvl
    · apply wp_ifElse_true (by change (boolToU32 (loc2 17 == loc2 16) != 0) = true; rw [hloc2_17, hloc2_16, hEqL]; simp [boolToU32])
      apply wp_localGet; apply wp_ret
      have hSC1 := substCacheValid_of_sl_ext C hInv hInv1 hExt1 hAg1 hSC
      refine ⟨Or.inr rfl, e, by change [loc2 0] = [e]; rw [hloc2_0], A1, hInv1, hExt1, hSC1, (hExt1.1 e heV).1, ?_⟩
      rw [(hExt1.1 e heV).2, hDen, VExpr.substLevels, ← hns.2.2, ← hnlD, hEqL, hExt1.2.2]
    · apply wp_ifElse_false (by
        change (boolToU32 (loc2 17 == loc2 16) != 0) = false
        rw [hloc2_17, hloc2_16, beq_eq_false_iff_ne.mpr hEqL]; simp [boolToU32])
      apply wp_nil; dsimp only; apply wp_localGet
      obtain ⟨fMs, fbMs, hEnvMs, hDecMs, hNpMs, hNrMs, hTrMs⟩ := C.mk_sort_call A1 nlvl hInv1 hnlV
      have hpopMs : popArgs fMs.numParams [loc2 17] = some ([nlvl], []) := by rw [hNpMs, hloc2_17]; rfl
      refine wp_call hEnvMs hDecMs hpopMs (hTrMs _ rfl) ?_
      rintro stMs ⟨res, hsMs, A2, hInv2, hExt2, hAg2, hresV, hresD⟩
      refine ⟨[res], by simp [hNrMs, hsMs, takeResults], ?_⟩
      apply wp_ret
      have hSC2 := substCacheValid_of_sl_ext C hInv1 hInv2 hExt2 hAg2 (substCacheValid_of_sl_ext C hInv hInv1 hExt1 hAg1 hSC)
      refine ⟨Or.inr rfl, res, rfl, A2, hInv2, hExt1.trans hExt2, hSC2, hresV, ?_⟩
      rw [hresD, hDen, VExpr.substLevels, ← hns.2.2, ← hnlD]

/-- Prefix stepping for `$expr_subst_levels_rec` (`spec_89`): handles `has_lp == 0`, `Sort` (tag 2),
    and L2 Subst Cache hit, handing off to `.block .empty slRecBlock` when `tag ≠ 2` and cache misses. -/
theorem wp_sl_rec_prefix {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {paramsOff argsOff len : UInt32} {lparams : List VName} {lvls : List VLevel}
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    {m g} (A : ArenaValid m g envV lctx) (e epoch : UInt32)
    (hInv : C.inv A) (hSC : SubstCacheValid A epoch (fun ex _ => ex.substLevels lparams lvls))
    (heV : A.exprValid e)
    (hCont : ∀ loc : Nat → UInt32,
      loc 0 = e → loc 1 = paramsOff → loc 2 = argsOff → loc 3 = len → loc 4 = epoch →
      loc 5 = exprAddr e → loc 6 = m.read32 (exprAddr e) → loc 7 = slCacheAddr e →
      m.read32 (exprAddr e) ≠ 2 →
      WasmWP env
        [.block .empty slRecBlock,
         .localGet 7, .localGet 0, .i32Store 2 0,
         .localGet 7, .i32Const 0, .i32Store 2 4,
         .localGet 7, .localGet 8, .i32Store 2 8,
         .localGet 7, .localGet 4, .i32Store 2 12,
         .localGet 8]
        ⟨loc, g, m, []⟩
        (SlRecPost env paramsOff argsOff len lparams lvls C A e epoch)) :
    WasmWP env slRecInstrs ⟨initLocals [e, paramsOff, argsOff, len, epoch], g, m, []⟩
      (SlRecPost env paramsOff argsOff len lparams lvls C A e epoch) := by
  unfold slRecInstrs
  let loc0 := initLocals [e, paramsOff, argsOff, len, epoch]
  apply wp_localGet
  obtain ⟨fLp, fbLp, hEnvLp, hDecLp, hNpLp, hNrLp, hTrLp⟩ := C.get_has_lp_call A e heV
  have hpopLp : popArgs fLp.numParams [loc0 0] = some ([e], []) := by rw [hNpLp]; rfl
  refine wp_call hEnvLp hDecLp hpopLp (hTrLp _ rfl) ?_
  rintro stLp ⟨hsLp, hgLp, hmLp⟩
  refine ⟨[if (A.denoteExpr e).hasLevelParam then 1 else 0], by simp [hNrLp, hsLp, takeResults], ?_⟩
  rw [hgLp, hmLp]; apply wp_i32Eqz
  cases hlp : (A.denoteExpr e).hasLevelParam with
  | false =>
    apply wp_ifElse_true (by decide)
    apply wp_localGet; apply wp_ret
    exact ⟨Or.inr rfl, e, rfl, A, hInv, ArenaExt.refl A, hSC, heV,
      (VExpr.substLevels_of_no_lp lparams lvls (A.denoteExpr e) hlp).symm⟩
  | true =>
    apply wp_ifElse_false (by decide)
    apply wp_nil; dsimp only
    have heLt := A.expr_valid_lt e heV
    have hMem := A.mem_size
    apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
    let loc5 := setAt loc0 5 ((0x06800000 : UInt32) + (loc0 0 <<< (5 &&& 31 : UInt32)))
    have hl5_5 : loc5 5 = exprAddr e := by unfold exprAddr loc5 loc0; simp [setAt, initLocals, List.getD]
    have hBnd0 : (exprAddr e).toNat + 4 ≤ m.sizeBytes := by
      have ha := exprAddr_toNat e heLt; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
    apply wp_localGet; apply wp_i32Load0 (by change (loc5 5).toNat + 4 ≤ m.sizeBytes; rw [hl5_5]; exact hBnd0)
    apply wp_localSet
    let loc6 := setAt loc5 6 (m.read32 (loc5 5))
    have hl6_6 : loc6 6 = m.read32 (exprAddr e) := by simp [loc6, setAt, hl5_5]
    have hl6_5 : loc6 5 = exprAddr e := by simp [loc6, setAt, hl5_5]
    have hl6_0 : loc6 0 = e := by simp [loc6, loc5, loc0, setAt, initLocals, List.getD]
    have hl6_1 : loc6 1 = paramsOff := by simp [loc6, loc5, loc0, setAt, initLocals, List.getD]
    have hl6_2 : loc6 2 = argsOff := by simp [loc6, loc5, loc0, setAt, initLocals, List.getD]
    have hl6_3 : loc6 3 = len := by simp [loc6, loc5, loc0, setAt, initLocals, List.getD]
    have hl6_4 : loc6 4 = epoch := by simp [loc6, loc5, loc0, setAt, initLocals, List.getD]
    apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
    by_cases hTag2 : m.read32 (exprAddr e) = 2
    · apply wp_ifElse_true (by change (boolToU32 (loc6 6 == 2) != 0) = true; rw [hl6_6, hTag2]; simp [boolToU32])
      exact wp_conseq (wp_sl_sort_branch C A e epoch loc6 hl6_0 hl6_1 hl6_2 hl6_3 hl6_5 hInv hSC heV hTag2)
        (fun c st1 hc => by cases c with | ret => exact hc | _ => exact False.elim hc)
    · apply wp_ifElse_false (by
        change (boolToU32 (loc6 6 == 2) != 0) = false; rw [hl6_6, beq_eq_false_iff_ne.mpr hTag2]; simp [boolToU32])
      apply wp_nil; dsimp only
      have hCAddr := slCacheAddr_toNat e
      have hSlot := slCacheSlot_lt e
      apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Mul
      apply wp_i32Const; apply wp_i32ShrU; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
      let loc7 := setAt loc6 7 ((0x38000000 : UInt32) + (((loc6 0 * 0x9E3779B1) >>> (20 &&& 31 : UInt32)) <<< (4 &&& 31 : UInt32)))
      have hl7_7 : loc7 7 = slCacheAddr e := by unfold slCacheAddr loc7; simp [setAt, hl6_0]
      have hl7_0 : loc7 0 = e := by simp [loc7, setAt, hl6_0]
      have hl7_1 : loc7 1 = paramsOff := by simp [loc7, setAt, hl6_1]
      have hl7_2 : loc7 2 = argsOff := by simp [loc7, setAt, hl6_2]
      have hl7_3 : loc7 3 = len := by simp [loc7, setAt, hl6_3]
      have hl7_4 : loc7 4 = epoch := by simp [loc7, setAt, hl6_4]
      have hl7_5 : loc7 5 = exprAddr e := by simp [loc7, setAt, hl6_5]
      have hl7_6 : loc7 6 = m.read32 (exprAddr e) := by simp [loc7, setAt, hl6_6]
      have hBnd12a : (slCacheAddr e).toNat + 12 < 2 ^ 32 := by omega
      have hBnd12b : (slCacheAddr e).toNat + 16 ≤ m.sizeBytes := by unfold Kernel.memSizeBytes at hMem; omega
      have hBndC0 : (slCacheAddr e).toNat + 4 ≤ m.sizeBytes := by unfold Kernel.memSizeBytes at hMem; omega
      have hBndC4a : (slCacheAddr e).toNat + 4 < 2 ^ 32 := by omega
      have hBndC4b : (slCacheAddr e).toNat + 8 ≤ m.sizeBytes := by unfold Kernel.memSizeBytes at hMem; omega
      have hBndC8a : (slCacheAddr e).toNat + 8 < 2 ^ 32 := by omega
      have hBndC8b : (slCacheAddr e).toNat + 12 ≤ m.sizeBytes := by unfold Kernel.memSizeBytes at hMem; omega
      apply wp_localGet; apply Wasm.VCG.wp_i32Load_add (by change (loc7 7).toNat + 12 < 2 ^ 32; rw [hl7_7]; exact hBnd12a)
        (by change (loc7 7).toNat + 16 ≤ m.sizeBytes; rw [hl7_7]; exact hBnd12b)
      apply wp_localGet; apply wp_i32Eq
      apply wp_localGet; apply wp_i32Load0 (by change (loc7 7).toNat + 4 ≤ m.sizeBytes; rw [hl7_7]; exact hBndC0)
      apply wp_localGet; apply wp_i32Eq
      apply wp_localGet; apply Wasm.VCG.wp_i32Load_add (by change (loc7 7).toNat + 4 < 2 ^ 32; rw [hl7_7]; exact hBndC4a)
        (by change (loc7 7).toNat + 8 ≤ m.sizeBytes; rw [hl7_7]; exact hBndC4b)
      apply wp_i32Eqz; apply wp_i32And; apply wp_i32And
      apply wp_ifElse
      · intro hHit
        have hEp : m.read32 (slCacheAddr e + 12) = epoch ∧ m.read32 (slCacheAddr e) = e := by
          change ((boolToU32 (m.read32 (loc7 7 + 12) == loc7 4) &&&
                   (boolToU32 (m.read32 (loc7 7) == loc7 0) &&& boolToU32 (m.read32 (loc7 7 + 4) == 0))) != 0) = true at hHit
          rw [hl7_7, hl7_4, hl7_0] at hHit
          cases h1 : (m.read32 (slCacheAddr e + 12) == epoch) <;>
          cases h2 : (m.read32 (slCacheAddr e) == e) <;>
          cases h3 : (m.read32 (slCacheAddr e + 4) == 0) <;>
          simp [h1, h2, h3, boolToU32] at hHit
          exact ⟨eq_of_beq h1, eq_of_beq h2⟩
        apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by change (loc7 7).toNat + 8 < 2 ^ 32; rw [hl7_7]; exact hBndC8a)
          (by change (loc7 7).toNat + 12 ≤ m.sizeBytes; rw [hl7_7]; exact hBndC8b)
        apply wp_ret
        have hHitValid := hSC (slCacheSlot e) hSlot (by rw [← slCacheAddr_eq e]; exact hEp.1)
          (by rw [← slCacheAddr_eq e, hEp.2]; exact heV)
        rw [← slCacheAddr_eq e, hEp.2] at hHitValid
        exact ⟨Or.inr rfl, m.read32 (slCacheAddr e + 8), by change [m.read32 (loc7 7 + 8)] = _; rw [hl7_7],
          A, hInv, ArenaExt.refl A, hSC, hHitValid.1, hHitValid.2⟩
      · intro _; apply wp_nil; dsimp only
        exact hCont loc7 hl7_0 hl7_1 hl7_2 hl7_3 hl7_4 hl7_5 hl7_6 hl7_7 hTag2

end Proofs.SubstRec
