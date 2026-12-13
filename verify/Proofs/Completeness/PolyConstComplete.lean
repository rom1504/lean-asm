import Proofs.Completeness.SortMissComplete

/-!
  `Proofs.Completeness.PolyConstComplete` — Real-Bytecode Polymorphic `Const`
  Level-Substitution Completeness on `Generated.All.allKernelEnv` under `ArenaBudget` + `ArenaMono`.

  Proves:
  1. `decode_expr_subst_levels_sort`: exact kernel-verified decode of `$expr_subst_levels`
     (`rawBody_expr_subst_levels`) through the `Sort` (`tag = 2`) branch.
  2. `expr_subst_levels_sort_complete_allKernelEnv`: real-bytecode completeness of
     `$expr_subst_levels` on `Sort u` (`tag = 2`, `d.lparams ≠ []`, `u.hasParam = true`),
     handling unchanged-level fast return and fresh-level `$expr_mk_sort` (L1 hit or L1 miss
     via `expr_mk_sort_miss_complete_allKernelEnv`).
  3. `r2_subst_levels_poly_triple`: real-bytecode completeness of `$r2_subst_levels`
     (`rawBody_r2_subst_levels`) for arbitrary polymorphic `d.type` (`d.lparams ≠ []` with
     `d.type.hasLevelParam = true`), handling both `g' 3 ≠ g 3` and `g' 3 = g 3` paths.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid

set_option maxRecDepth 8192 in
/-- Exact kernel-verified decode of `$expr_subst_levels` (`func 85`) through the `Sort` (`tag = 2`) branch. -/
theorem decode_expr_subst_levels_sort :
    ∃ rest, Decode.decodeBody rawBody_expr_subst_levels = some ⟨16,
      [.localGet 3, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
       .i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 4,
       .localGet 0, .call FuncId.expr_get_has_lp, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
       .localGet 4, .i32Load 2 0, .localSet 5,
       .localGet 5, .i32Const 2, .i32Eq,
       .ifElse .empty
         [.localGet 4, .i32Load 2 4, .localSet 7,
          .localGet 7, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
          .localGet 7, .localGet 1, .localGet 2, .localGet 3, .call 43, .localSet 8,
          .localGet 8, .localGet 7, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
          .localGet 8, .call FuncId.expr_mk_sort, .ret] []] ++ rest⟩ :=
  ⟨_, rfl⟩

/-- Real-bytecode `$expr_get_has_lp` triple for any valid expression `e` (both `hasLp = false` and `hasLp = true`). -/
theorem expr_get_has_lp_triple {envM : ModuleEnv} {m : ByteMem} {g : Nat → UInt32}
    {e : UInt32} (hsize : Kernel.memSizeBytes ≤ m.sizeBytes) (heLt : e.toNat < exprMaxEntries) :
    WasmTriple envM (fun st => st = ⟨initLocals [e], g, m, []⟩)
      [.localGet 0, .i32Const 3, .i32ShrU, .i32Load8U 0 0x62000000, .localGet 0, .i32Const 7, .i32And, .i32ShrU, .i32Const 1, .i32And]
      (FuncPost (fun st' => st'.stack = [boolToU32 (exprHasLpBit m e)] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold FuncPost; have hms : Kernel.memSizeBytes = 2147483648 := rfl; have hmax : exprMaxEntries = 20971519 := rfl
  have h3 : (3 : UInt32) &&& 31 = 3 := (by decide); have hbase : (0x62000000 : UInt32).toNat = 1644167168 := rfl
  have hsh : (e >>> (3 &&& 31)).toNat = e.toNat / 8 := by
    rw [h3, UInt32.toNat_shiftRight]; have h3m : (3 : UInt32).toNat % 32 = 3 := (by decide)
    rw [h3m, Nat.shiftRight_eq_div_pow]
  apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU; wasm_norm
  apply wp_i32Load8U_add (by omega) (by omega)
  apply wp_localGet; apply wp_i32Const; apply wp_i32And; apply wp_i32ShrU; apply wp_i32Const; apply wp_i32And; apply wp_nil; wasm_norm
  have h31 : (e &&& 7) &&& 31 = e &&& 7 := by
    apply u32_eq_of_toNat
    have hle : (e &&& 7).toNat ≤ 7 := by rw [UInt32.toNat_and]; exact Nat.and_le_right
    rw [UInt32.toNat_and]; have : (31 : UInt32).toNat = 2 ^ 5 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hbit : (((m.read8 (e >>> (3 &&& 31) + 0x62000000)).toUInt32 >>> ((e &&& 7) &&& 31)) &&& 1) =
      boolToU32 (exprHasLpBit m e) := by
    rw [h3, h31, UInt32.add_comm (e >>> 3) 0x62000000]
    unfold exprHasLpBit boolToU32
    have hvLe : ((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7) &&& 1).toNat ≤ 1 := by
      rw [UInt32.toNat_and]; exact Nat.and_le_right
    generalize ((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7) &&& 1) = v at hvLe ⊢
    by_cases h0 : v = 0
    · simp [h0]
    · have hv1 : v = 1 := by
        apply u32_eq_of_toNat
        have hne0 : v.toNat ≠ 0 := fun h => h0 (u32_eq_of_toNat h)
        have : (1 : UInt32).toNat = 1 := rfl; omega
      simp [hv1]
  exact ⟨Or.inl trivial, by rw [hbit], trivial, trivial⟩

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$expr_subst_levels` (`spec_85`) Completeness on `Sort u` (`tag = 2`)**
    on `allKernelEnv` when `d.lparams ≠ []` (`n ≠ 0`) and `u.hasParam = true`:
    given a `$level_subst` (`func 43`) completeness triple producing `newLvl` denoting
    `u.substParams ps ls` and an `$expr_mk_sort` completeness triple for `newLvl`
    (discharged on L1 miss by `expr_mk_sort_miss_complete_allKernelEnv` or on L1 hit),
    returns non-zero `res` denoting `.sort (u.substParams ps ls)` under `ArenaBudget` + `ArenaMono`. -/
theorem expr_subst_levels_sort_complete_allKernelEnv
    {m g env l1 e1 l2 e2 l3 e3 dRem} (S : CompleteState m g env) (_B : ArenaBudget m g l1 e1 dRem)
    {e pOff aOff n : UInt32} {u : VLevel} {ps : List VName} {ls : List VLevel}
    (heV : S.f3.arena.exprValid e) (heD : S.f3.arena.denoteExpr e = .sort u)
    (hnNe0 : n ≠ 0) (huParam : u.hasParam = true)
    (hLvlSubst :
      let lvl := m.read32 (exprAddr e + 4)
      ∃ body43 : FuncBody, allKernelEnv 43 = some { numParams := 4, numResults := 1, rawBytes := spec_43.rawBytes } ∧
        Decode.decodeBody spec_43.rawBytes = some body43 ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [lvl, pOff, aOff, n], g, m, []⟩) body43.instrs
          (FuncPost (fun st1 => ∃ newLvl : UInt32, st1.stack = [newLvl] ∧
            ArenaBudget st1.mem st1.globals l2 e2 dRem ∧
            ∃ S1 : CompleteState st1.mem st1.globals env,
              ArenaMono S.f3.arena S1.f3.arena ∧ S1.f3.arena.lvlValid newLvl ∧
              S1.f3.arena.denoteLevel newLvl = VLevel.subst ps ls u ∧
              (newLvl = lvl → st1.globals 3 = g 3 → st1.globals 4 = g 4) ∧
              (newLvl ≠ lvl → WasmTriple allKernelEnv (fun st => st = ⟨initLocals [newLvl], st1.globals, st1.mem, []⟩)
                exprMkSortInstrs
                (FuncPost (fun st2 => ∃ res : UInt32, res ≠ 0 ∧ st2.stack = [res] ∧
                  ArenaBudget st2.mem st2.globals l3 e3 dRem ∧
                  ∃ S2 : CompleteState st2.mem st2.globals env,
                    ArenaMono S1.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid res ∧
                    S2.f3.arena.denoteExpr res = .sort (S1.f3.arena.denoteLevel newLvl) ∧
                    (st2.globals 3 = g 3 → st2.globals 4 = g 4)))))))
    (hl3Le : l3 ≤ l2) (he3Le : e3 ≤ e2) :
    ∃ body : FuncBody, Decode.decodeBody rawBody_expr_subst_levels = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e, pOff, aOff, n], g, m, []⟩) body.instrs
        (FuncPost (fun st' => ∃ res : UInt32, res ≠ 0 ∧ st'.stack = [res] ∧
          ArenaBudget st'.mem st'.globals l3 e3 dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env,
            ArenaMono S.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid res ∧
            S2.f3.arena.denoteExpr res = (VExpr.sort u).substLevels ps ls ∧
            (st'.globals 3 = g 3 → st'.globals 4 = g 4))) := by
  have h49 : allKernelEnv FuncId.expr_get_has_lp = some { numParams := 1, numResults := 1, rawBytes := rawBody_expr_get_has_lp } :=
    subVertical_allKernelEnv.get (by decide) rfl
  have h66 : allKernelEnv FuncId.expr_mk_sort = some { numParams := 1, numResults := 1, rawBytes := rawBody_expr_mk_sort } :=
    subVertical_allKernelEnv.get (by decide) rfl
  obtain ⟨rest, hdec85⟩ := decode_expr_subst_levels_sort
  obtain ⟨body43, h43, hdec43, hTr43⟩ := hLvlSubst
  have hspec := S.f3.arena.expr_node_spec e heV; rw [heD] at hspec
  obtain ⟨htag, hlvlV, hlvlD⟩ := hspec
  have hlt := S.f3.arena.expr_valid_lt e heV; have hea := exprAddr_toNat e hlt
  have hmax : exprMaxEntries = 20971519 := rfl; have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hsz := S.f3.arena.mem_size; have h4n : (4 : UInt32).toNat = 4 := rfl
  have hlpTrue : exprHasLpBit m e = true := by
    rw [S.f3.arena.expr_lp_sound e heV, heD]; exact huParam
  have hlvlNe0 : m.read32 (exprAddr e + 4) ≠ 0 := by
    intro hz; have hns := S.f3.arena.lvl_node_spec _ hlvlV; rw [hlvlD] at hns
    cases u <;> simp [VLevel.hasParam] at huParam <;> exact hns.1 hz
  refine ⟨_, hdec85, ?_⟩
  rintro _ rfl; unfold FuncPost; simp only [List.cons_append, List.nil_append]
  apply wp_localGet; apply wp_i32Eqz; wasm_norm
  apply wp_ifElse_false (by rw [beq_false_of_ne hnNe0]; rfl); apply wp_nil
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
  have h5s : (5 : UInt32) &&& 31 = 5 := (by decide)
  have heaEq : (0x06800000 : UInt32) + (e <<< (5 &&& 31)) = exprAddr e := by rw [h5s]; rfl
  apply wp_localGet; wasm_norm
  refine wp_call h49 decode_expr_get_has_lp (by rfl) (expr_get_has_lp_triple hsz hlt _ rfl) ?_
  rintro stH ⟨hstkH, hgH, hmH⟩; rw [hlpTrue] at hstkH
  refine ⟨[1], by simp [hstkH, boolToU32, takeResults], ?_⟩; rw [hgH, hmH]
  apply wp_i32Eqz; apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet; wasm_norm; rw [heaEq]
  apply wp_i32Load0 (by omega); rw [htag]; apply wp_localSet
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; wasm_norm
  apply wp_ifElse_true (by decide)
  apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by omega); apply wp_localSet
  apply wp_localGet; apply wp_i32Eqz; wasm_norm
  apply wp_ifElse_false (by rw [beq_false_of_ne hlvlNe0]; rfl); apply wp_nil
  apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; wasm_norm
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call h43 hdec43 (by rfl) (hTr43 _ rfl) ?_
  rintro st1 ⟨newLvl, hstk1, B1, S1, hMono1, hnlV, hnlD, hEqSame, hMkSort⟩
  refine ⟨[newLvl], by simp [hstk1, takeResults], ?_⟩
  apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32Eq; wasm_norm
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  by_cases hSame : newLvl = m.read32 (exprAddr e + 4)
  · apply wp_ifElse_true (by simp [hSame, boolToU32])
    apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply wp_ret
    obtain ⟨heV1, heD1⟩ := hMono1.1 e heV
    have hD1 : S1.f3.arena.denoteExpr e = (VExpr.sort u).substLevels ps ls := by
      rw [heD1, heD]; simp only [VExpr.substLevels]
      congr 1; rw [← hnlD, hSame, (hMono1.2 _ hlvlV).2, hlvlD]
    exact ⟨Or.inr trivial, e, S.f3.arena.expr_valid_ne0 e heV, rfl, B1.mono hl3Le he3Le (Nat.le_refl _),
      S1, hMono1, heV1, hD1, hEqSame hSame⟩
  · apply wp_ifElse_false (by rw [beq_false_of_ne hSame]; decide); apply wp_nil
    apply wp_localGet; wasm_norm
    refine wp_call h66 decode_expr_mk_sort (by rfl) (hMkSort hSame _ rfl) ?_
    rintro st2 ⟨res, hres0, hstk2, B2, S2, hMono2, hresV, hresD, hg4⟩
    refine ⟨[res], by simp [hstk2, takeResults], ?_⟩
    apply wp_ret
    exact ⟨Or.inr trivial, res, hres0, rfl, B2, S2, hMono1.trans hMono2, hresV,
      by rw [hresD, hnlD]; rfl, hg4⟩

/-- **Real-Bytecode `$r2_subst_levels` (`spec_148`) Completeness on Polymorphic Expressions**
    (`d.lparams ≠ []` with `d.type.hasLevelParam = true`):
    composes any `$expr_subst_levels` completeness triple (including `expr_subst_levels_sort_complete_allKernelEnv`)
    through the real `r2SubstLevelsInstrs` rollback wrapper, preserving `ArenaBudget`, `CompleteState`, and `ArenaMono`. -/
theorem r2_subst_levels_poly_triple
    {envM : ModuleEnv} (hsub : SubVerticalNonTyping envM)
    {m g env l1 e1 l2 e2 dRem} (S : CompleteState m g env) (_B : ArenaBudget m g l1 e1 dRem)
    {e pOff aOff n : UInt32} {ps : List VName} {ls : List VLevel}
    (hSubst :
      ∃ body85 : FuncBody, Decode.decodeBody rawBody_expr_subst_levels = some body85 ∧
        WasmTriple envM (fun st => st = ⟨initLocals [e, pOff, aOff, n], g, m, []⟩) body85.instrs
          (FuncPost (fun st1 => ∃ res : UInt32, res ≠ 0 ∧ st1.stack = [res] ∧
            ArenaBudget st1.mem st1.globals l2 e2 dRem ∧
            ∃ S2 : CompleteState st1.mem st1.globals env,
              ArenaMono S.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid res ∧
              S2.f3.arena.denoteExpr res = (S.f3.arena.denoteExpr e).substLevels ps ls ∧
              (st1.globals 3 = g 3 → st1.globals 4 = g 4)))) :
    WasmTriple envM (fun st => st = ⟨initLocals [e, pOff, aOff, n], g, m, []⟩) r2SubstLevelsInstrs
      (FuncPost (fun st' => ∃ res : UInt32, res ≠ 0 ∧ st'.stack = [res] ∧
        ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
        ∃ S2 : CompleteState st'.mem st'.globals env,
          ArenaMono S.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid res ∧
          S2.f3.arena.denoteExpr res = (S.f3.arena.denoteExpr e).substLevels ps ls)) := by
  have h85 : envM FuncId.expr_subst_levels = some { numParams := 4, numResults := 1, rawBytes := rawBody_expr_subst_levels } :=
    hsub.get (by decide) rfl
  obtain ⟨body85, hdec85, hTr85⟩ := hSubst
  rintro _ rfl; unfold r2SubstLevelsInstrs FuncPost
  apply wp_globalGet; apply wp_localSet; apply wp_globalGet; apply wp_localSet
  apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; wasm_norm
  refine wp_call h85 hdec85 (by rfl) (hTr85 _ rfl) ?_
  rintro st1 ⟨res, hres0, hstk1, B2, S2, hMono2, hresV, hresD, hg4⟩
  refine ⟨[res], by simp [hstk1, takeResults], ?_⟩
  apply wp_localSet; apply wp_globalGet; apply wp_localGet; apply wp_i32Eq; wasm_norm
  by_cases hg3 : st1.globals 3 = g 3
  · apply wp_ifElse_true (by simp [hg3, boolToU32])
    apply wp_localGet; apply wp_globalSet; apply wp_nil; apply wp_localGet; apply wp_nil; wasm_norm
    have hEqG : setAt st1.globals 4 (g 4) = st1.globals := by
      funext i; by_cases hi : i = 4
      · subst hi; simp [setAt, hg4 hg3]
      · simp [setAt, hi]
    rw [show (if (5 == 6) = true then res else if (5 == 5) = true then g 4 else if (5 == 4) = true then g 3 else 0) = g 4 from rfl]
    rw [show (if (5 == 6) = true then res else g 4) = g 4 from rfl, hEqG]
    exact ⟨Or.inl trivial, res, hres0, rfl, B2, S2, hMono2, hresV, hresD⟩
  · apply wp_ifElse_false (by simp [beq_false_of_ne hg3, boolToU32]); apply wp_nil
    apply wp_localGet; apply wp_nil; wasm_norm
    exact ⟨Or.inl trivial, res, hres0, rfl, B2, S2, hMono2, hresV, hresD⟩

end Proofs.Completeness
