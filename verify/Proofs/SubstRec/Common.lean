import Proofs.SubstRec.Cache

namespace Proofs.SubstRec

open Wasm Wasm.VCG Wasm.Hoare Spec Generated.All Generated.Vertical Proofs.VerticalCore

/-- Local function-ID abbreviations for callees not yet listed in `Generated.Vertical.FuncId`. -/
abbrev fid_expr_mk_app : Nat := 70
abbrev fid_expr_mk_let : Nat := 74
abbrev fid_expr_mk_proj : Nat := 78

/-! ## Section 2: Arena-Monotonic Constructor Contract for Recursive Substitution -/

/-- Hoare-level contract for expression constructors (`mk_bvar` 64, `mk_sort` 66, `mk_app` 70,
    `mk_lam` 72, `mk_forall` 73, `mk_let` 74, `mk_proj` 78, `mk_mdata` 79).
    Each constructor monotonically extends `ArenaValid`, leaves the L2 Subst Cache
    `[0x38000000, 0x38010000)` and any disjoint caller buffer untouched, and returns
    a valid node denoting the expected `Spec.VExpr`.

    Note: `64, 66, 72, 73, 74, 78, 79` are all proved directly from compiled bytecode in
    `Proofs.ArenaAlloc`; `70` (`$expr_mk_app`) is parameterized here cleanly pending `i64`
    decoder support in `Wasm.Decode`. -/
structure SubstCtorContract (env : ModuleEnv) (envV : VEnv) (lctx : VLctx)
    (roBase : UInt32) (roLen : Nat) where
  /-- Extra invariant maintained across constructor calls (e.g., const/decl lists outside Subst Cache). -/
  inv : ∀ {m g}, ArenaValid m g envV lctx → Prop
  inv_of_subst_cache : ∀ {m m' g g'} (A : ArenaValid m g envV lctx) (A' : ArenaValid m' g' envV lctx),
    inv A → A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
    (∀ x : UInt32, ¬ SubstCacheModRegion x.toNat → m'.read8 x = m.read8 x) →
    (∀ i, i ≠ 21 → g' i = g i) → inv A'
  old_valid_of_cache : ∀ {m m' g g'} (A : ArenaValid m g envV lctx) (A' : ArenaValid m' g' envV lctx),
    inv A → inv A' → ArenaExt A A' →
    ∀ epoch : UInt32, ∀ s : Nat, s < 4096 →
      let addr := (0x38000000 : UInt32) + UInt32.ofNat (s * 16)
      m.read32 (addr + 12) = epoch → A'.exprValid (m.read32 addr) → A.exprValid (m.read32 addr)
  mk_bvar_call : ∀ {m g} (A : ArenaValid m g envV lctx) (idx : UInt32),
    inv A →
    ∃ fSpec fb, env 64 = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 1 ∧ fSpec.numResults = 1 ∧
      WasmTriple env
        (fun st => st = ⟨initLocals [idx], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧
            memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            BufPreserved m st'.mem roBase roLen ∧
            A'.exprValid res ∧ A'.denoteExpr res = .bvar idx.toNat))
  mk_sort_call : ∀ {m g} (A : ArenaValid m g envV lctx) (lvl : UInt32),
    inv A → A.lvlValid lvl →
    ∃ fSpec fb, env 66 = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 1 ∧ fSpec.numResults = 1 ∧
      WasmTriple env
        (fun st => st = ⟨initLocals [lvl], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧
            memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            BufPreserved m st'.mem roBase roLen ∧
            A'.exprValid res ∧ A'.denoteExpr res = .sort (A.denoteLevel lvl)))
  mk_app_call : ∀ {m g} (A : ArenaValid m g envV lctx) (fn arg : UInt32),
    inv A → A.exprValid fn → A.exprValid arg →
    ∃ fSpec fb, env 70 = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 2 ∧ fSpec.numResults = 1 ∧
      WasmTriple env
        (fun st => st = ⟨initLocals [fn, arg], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧
            memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            BufPreserved m st'.mem roBase roLen ∧
            A'.exprValid res ∧ A'.denoteExpr res = .app (A.denoteExpr fn) (A.denoteExpr arg)))
  mk_lam_call : ∀ {m g} (A : ArenaValid m g envV lctx) (nm ty body bi : UInt32),
    inv A → A.exprValid ty → A.exprValid body →
    ∃ fSpec fb, env 72 = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 4 ∧ fSpec.numResults = 1 ∧
      WasmTriple env
        (fun st => st = ⟨initLocals [nm, ty, body, bi], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧
            memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            BufPreserved m st'.mem roBase roLen ∧
            A'.exprValid res ∧ A'.denoteExpr res = .lam nm (A.denoteExpr ty) (A.denoteExpr body) bi))
  mk_forall_call : ∀ {m g} (A : ArenaValid m g envV lctx) (nm ty body bi : UInt32),
    inv A → A.exprValid ty → A.exprValid body →
    ∃ fSpec fb, env 73 = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 4 ∧ fSpec.numResults = 1 ∧
      WasmTriple env
        (fun st => st = ⟨initLocals [nm, ty, body, bi], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧
            memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            BufPreserved m st'.mem roBase roLen ∧
            A'.exprValid res ∧ A'.denoteExpr res = .forallE nm (A.denoteExpr ty) (A.denoteExpr body) bi))
  mk_let_call : ∀ {m g} (A : ArenaValid m g envV lctx) (nm ty val body : UInt32),
    inv A → A.exprValid ty → A.exprValid val → A.exprValid body →
    ∃ fSpec fb, env 74 = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 4 ∧ fSpec.numResults = 1 ∧
      WasmTriple env
        (fun st => st = ⟨initLocals [nm, ty, val, body], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧
            memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            BufPreserved m st'.mem roBase roLen ∧
            A'.exprValid res ∧ A'.denoteExpr res = .letE nm (A.denoteExpr ty) (A.denoteExpr val) (A.denoteExpr body)))
  mk_proj_call : ∀ {m g} (A : ArenaValid m g envV lctx) (sn idx struct : UInt32),
    inv A → A.exprValid struct →
    ∃ fSpec fb, env 78 = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 3 ∧ fSpec.numResults = 1 ∧
      WasmTriple env
        (fun st => st = ⟨initLocals [sn, idx, struct], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧
            memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            BufPreserved m st'.mem roBase roLen ∧
            A'.exprValid res ∧ A'.denoteExpr res = .proj sn idx (A.denoteExpr struct)))
  mk_mdata_call : ∀ {m g} (A : ArenaValid m g envV lctx) (inner : UInt32),
    inv A → A.exprValid inner →
    ∃ fSpec fb, env 79 = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 1 ∧ fSpec.numResults = 1 ∧
      WasmTriple env
        (fun st => st = ⟨initLocals [inner], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧
            memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            BufPreserved m st'.mem roBase roLen ∧
            A'.exprValid res ∧ A'.denoteExpr res = .mdata (A.denoteExpr inner)))

/-! ## Section 3: Full Recursive Instantiation (`$r2_subst_bvar_leaf` 130, `$r2_inst_rev_closed_rec` 131, `$r2_inst_rev_closed` 132) -/

/-- Valid closed-argument array at `[argsPtr, argsPtr + n * 4)` denoting `args : List VExpr`. -/
def ArgsValid {m g envV lctx} (A : ArenaValid m g envV lctx)
    (argsPtr : UInt32) (n : Nat) (args : List VExpr) : Prop :=
  args.length = n ∧
  argsPtr.toNat + n * 4 < 2 ^ 32 ∧
  argsPtr.toNat + n * 4 ≤ Kernel.memSizeBytes ∧
  (∀ i (hi : i < args.length),
    let id := m.read32 (argsPtr + UInt32.ofNat (i * 4))
    A.exprValid id ∧ A.denoteExpr id = args[i])

theorem ArgsValid.of_ext {m m' g g' envV lctx}
    {A : ArenaValid m g envV lctx} {A' : ArenaValid m' g' envV lctx}
    {argsPtr : UInt32} {n : Nat} {args : List VExpr}
    (hArgs : ArgsValid A argsPtr n args) (hExt : ArenaExt A A')
    (hBuf : BufPreserved m m' argsPtr n) :
    ArgsValid A' argsPtr n args := by
  have h1 := hArgs.1; have h2 := hArgs.2.1; have h3 := hArgs.2.2.1
  refine ⟨h1, h2, h3, fun i hi => ?_⟩
  have hi4 : i * 4 < 2 ^ 32 := by omega
  have hOf : (UInt32.ofNat (i * 4)).toNat = i * 4 := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hi4]
  have hAddr : (argsPtr + UInt32.ofNat (i * 4)).toNat = argsPtr.toNat + i * 4 := by
    rw [UInt32.toNat_add, hOf]; omega
  have hEq : m'.read32 (argsPtr + UInt32.ofNat (i * 4)) = m.read32 (argsPtr + UInt32.ofNat (i * 4)) :=
    (read32_eq_of_memAgreeOn hBuf (by omega) (by omega) (by omega)).symm
  rw [hEq]
  obtain ⟨hv, hd⟩ := hArgs.2.2.2 i hi
  obtain ⟨hv', hd'⟩ := hExt.1 _ hv
  exact ⟨hv', hd'.trans hd⟩

theorem decode_spec_130 :
    Decode.decodeBody spec_130.rawBytes = some ⟨1,
      [.localGet 1, .localGet 4, .i32LtU,
       .ifElse .empty [.localGet 0, .ret] [],
       .localGet 1, .localGet 4, .i32Sub, .localSet 5,
       .localGet 5, .localGet 3, .i32LtU,
       .ifElse .empty
         [.localGet 2, .localGet 3, .i32Const 1, .i32Sub, .localGet 5, .i32Sub,
          .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .ret] [],
       .localGet 1, .localGet 3, .i32Sub, .call FuncId.expr_mk_bvar]⟩ := rfl

private theorem u32_sub_toNat {a b : UInt32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt32.toNat_sub_of_le a b (UInt32.le_iff_toNat_le.mpr h)

/-- **Hoare Triple (`$r2_subst_bvar_leaf` 130)**: Soundness of `BVar` leaf substitution for
    arbitrary `idx`, `depth`, and closed argument array `args` of length `n`. -/
theorem r2_subst_bvar_leaf_triple {env : ModuleEnv} {m g envV lctx}
    (A : ArenaValid m g envV lctx)
    (argsPtr : UInt32) (n : UInt32) (args : List VExpr)
    (C : SubstCtorContract env envV lctx argsPtr n.toNat)
    (hInv : C.inv A) (hArgs : ArgsValid A argsPtr n.toNat args)
    (e idx depth : UInt32) (heV : A.exprValid e) (heDen : A.denoteExpr e = .bvar idx.toNat) :
    WasmTriple env
      (fun st => st = ⟨initLocals [e, idx, argsPtr, n, depth], g, m, []⟩)
      [.localGet 1, .localGet 4, .i32LtU,
       .ifElse .empty [.localGet 0, .ret] [],
       .localGet 1, .localGet 4, .i32Sub, .localSet 5,
       .localGet 5, .localGet 3, .i32LtU,
       .ifElse .empty
         [.localGet 2, .localGet 3, .i32Const 1, .i32Sub, .localGet 5, .i32Sub,
          .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .ret] [],
       .localGet 1, .localGet 3, .i32Sub, .call FuncId.expr_mk_bvar]
      (FuncPost (fun st' =>
        ∃ res, st'.stack = [res] ∧
        ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
          C.inv A' ∧ ArenaExt A A' ∧
          memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
          BufPreserved m st'.mem argsPtr n.toNat ∧
          A'.exprValid res ∧
          A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (.bvar idx.toNat))) := by
  rintro _ rfl; unfold FuncPost
  apply wp_localGet; apply wp_localGet; apply wp_i32LtU
  by_cases hLtD : idx < depth
  · have hLtN : idx.toNat < depth.toNat := by rwa [UInt32.lt_iff_toNat_lt] at hLtD
    apply wp_ifElse_true (by simp [initLocals, hLtD, Wasm.boolToU32])
    apply wp_localGet; apply wp_ret
    exact ⟨Or.inr rfl, e, rfl, A, hInv, ArenaExt.refl A, fun _ _ _ => rfl, fun _ _ _ => rfl,
           heV, by simp [heDen, VExpr.instantiateRevClosed, hLtN]⟩
  · have hGeD : depth.toNat ≤ idx.toNat := by
      rw [UInt32.lt_iff_toNat_lt] at hLtD; omega
    have hRelNat : (idx - depth).toNat = idx.toNat - depth.toNat := u32_sub_toNat hGeD
    apply wp_ifElse_false (by simp [initLocals, hLtD, Wasm.boolToU32])
    apply wp_nil; apply wp_localGet; apply wp_localGet; apply wp_i32Sub; apply wp_localSet
    apply wp_localGet; apply wp_localGet; apply wp_i32LtU
    by_cases hLtN : idx - depth < n
    · have hRelLt : idx.toNat - depth.toNat < n.toNat := by
        rw [UInt32.lt_iff_toNat_lt, hRelNat] at hLtN; exact hLtN
      have hIdxRev : (n - 1 - (idx - depth)).toNat = n.toNat - 1 - (idx.toNat - depth.toNat) := by
        have h1 : (1 : UInt32).toNat ≤ n.toNat := by simp only [UInt32.toNat_ofNat]; omega
        have hn1 : (n - 1).toNat = n.toNat - 1 := u32_sub_toNat h1
        have h2 : (idx - depth).toNat ≤ (n - 1).toNat := by rw [hn1, hRelNat]; omega
        rw [u32_sub_toNat h2, hn1, hRelNat]
      have h2 : (2 : UInt32) &&& 31 = 2 := by decide
      have hSh : ((n - 1 - (idx - depth)) <<< 2).toNat = (n.toNat - 1 - (idx.toNat - depth.toNat)) * 4 := by
        rw [UInt32.toNat_shiftLeft, hIdxRev]
        have : (2 : UInt32).toNat % 32 = 2 := by decide
        rw [this, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]
        have hLt4 : (n.toNat - 1 - (idx.toNat - depth.toNat)) * 4 < 2 ^ 32 := by
          have := hArgs.2.1; omega
        rw [Nat.mod_eq_of_lt hLt4]
      have hAddrN : (argsPtr + ((n - 1 - (idx - depth)) <<< 2)).toNat =
          argsPtr.toNat + (n.toNat - 1 - (idx.toNat - depth.toNat)) * 4 := by
        rw [UInt32.toNat_add, hSh]; have := hArgs.2.1; omega
      have hAddrEq : argsPtr + ((n - 1 - (idx - depth)) <<< 2) =
          argsPtr + UInt32.ofNat ((n.toNat - 1 - (idx.toNat - depth.toNat)) * 4) := by
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (argsPtr + ((n - 1 - (idx - depth)) <<< 2)).toNat =
               (argsPtr + UInt32.ofNat ((n.toNat - 1 - (idx.toNat - depth.toNat)) * 4)).toNat
        have hOf : (UInt32.ofNat ((n.toNat - 1 - (idx.toNat - depth.toNat)) * 4)).toNat =
            (n.toNat - 1 - (idx.toNat - depth.toNat)) * 4 := by
          rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by have := hArgs.2.1; omega)]
        rw [hAddrN, UInt32.toNat_add, hOf]
        have := hArgs.2.1; omega
      apply wp_ifElse_true (by simp [setAt, initLocals, hLtN, Wasm.boolToU32])
      apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Sub; apply wp_localGet
      apply wp_i32Sub; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
      apply Wasm.VCG.wp_i32Load_add
      · simp only [setAt, initLocals, h2, show ((2 : Nat) == 5) = false by decide,
          show ((3 : Nat) == 5) = false by decide, show ((5 : Nat) == 5) = true by decide,
          Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        rw [hAddrN]; have := hArgs.2.1; simp only [UInt32.toNat_ofNat]; omega
      · simp only [setAt, initLocals, h2, show ((2 : Nat) == 5) = false by decide,
          show ((3 : Nat) == 5) = false by decide, show ((5 : Nat) == 5) = true by decide,
          Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        rw [hAddrN]; have := hArgs.2.2.1; have := A.mem_size; simp only [UInt32.toNat_ofNat]; omega
      apply wp_ret
      have hNotLt : ¬ (idx.toNat < depth.toNat) := by omega
      have hLen : args.length = n.toNat := hArgs.1
      obtain ⟨hv, hd⟩ := hArgs.2.2.2 (n.toNat - 1 - (idx.toNat - depth.toNat)) (by omega)
      refine ⟨Or.inr rfl, _, by simp [setAt, initLocals, h2, hAddrEq], A, hInv, ArenaExt.refl A,
              fun _ _ _ => rfl, fun _ _ _ => rfl, hv, ?_⟩
      simp only [VExpr.instantiateRevClosed, hNotLt, ↓reduceIte, hLen, hRelLt, ↓reduceDIte]
      exact hd
    · have hGeN : n.toNat ≤ idx.toNat - depth.toNat := by
        rw [UInt32.lt_iff_toNat_lt, hRelNat] at hLtN; omega
      have hSubNat : (idx - n).toNat = idx.toNat - n.toNat := u32_sub_toNat (by omega)
      obtain ⟨fSpec, fb, hEnv64, hDec64, hPar64, hRes64, hTr64⟩ := C.mk_bvar_call A (idx - n) hInv
      apply wp_ifElse_false (by simp [setAt, initLocals, hLtN, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_localGet; apply wp_i32Sub
      apply wp_call hEnv64 hDec64 (by rw [hPar64]; rfl) (hTr64 _ (by simp [setAt, initLocals]))
      · intro st1 ⟨res, hstk1, A', hInv', hExt', hSC', hBuf', hresV, hresDen⟩
        refine ⟨[res], by rw [hstk1, hRes64]; rfl, ?_⟩
        apply wp_nil
        have hNotLt : ¬ (idx.toNat < depth.toNat) := by omega
        have hNotRel : ¬ (idx.toNat - depth.toNat < n.toNat) := by omega
        refine ⟨Or.inl rfl, res, rfl, A', hInv', hExt', hSC', hBuf', hresV, ?_⟩
        simp only [VExpr.instantiateRevClosed, hNotLt, ↓reduceIte, hArgs.1, hNotRel, ↓reduceDIte]
        rw [hresDen, hSubNat]

/-- Pure-math helper: `sizeOf` of strict children of `VExpr` constructors. -/
theorem sizeOf_app_lt (f a : VExpr) :
    sizeOf f < sizeOf (VExpr.app f a) ∧ sizeOf a < sizeOf (VExpr.app f a) := by
  simp only [VExpr.app.sizeOf_spec]; omega

theorem sizeOf_lam_lt (n ty b bi) :
    sizeOf ty < sizeOf (VExpr.lam n ty b bi) ∧ sizeOf b < sizeOf (VExpr.lam n ty b bi) := by
  simp only [VExpr.lam.sizeOf_spec]; omega

theorem sizeOf_forall_lt (n ty b bi) :
    sizeOf ty < sizeOf (VExpr.forallE n ty b bi) ∧ sizeOf b < sizeOf (VExpr.forallE n ty b bi) := by
  simp only [VExpr.forallE.sizeOf_spec]; omega

theorem sizeOf_let_lt (n ty v b) :
    sizeOf ty < sizeOf (VExpr.letE n ty v b) ∧
    sizeOf v < sizeOf (VExpr.letE n ty v b) ∧
    sizeOf b < sizeOf (VExpr.letE n ty v b) := by
  simp only [VExpr.letE.sizeOf_spec]; omega

theorem sizeOf_proj_lt (sn i s) :
    sizeOf s < sizeOf (VExpr.proj sn i s) := by
  simp only [VExpr.proj.sizeOf_spec]; omega

theorem sizeOf_mdata_lt (e) :
    sizeOf e < sizeOf (VExpr.mdata e) := by
  simp only [VExpr.mdata.sizeOf_spec]; omega

/-- Single-variable instantiation equals 1-element `instantiateRevClosed` when `val` is closed. -/
theorem VExpr.instantiateRevClosed_singleton (val : VExpr) (hClosed : val.looseBVarRange = 0) :
    ∀ (e : VExpr) (depth : Nat),
      VExpr.instantiateRevClosed [val] depth e = VExpr.instantiate1At val depth e
  | .bvar idx, depth => by
    unfold VExpr.instantiateRevClosed VExpr.instantiate1At
    split
    · rfl
    · split
      · rename_i hge hlt
        have heq : idx = depth := by omega
        simp [heq, VExpr.liftBVars_of_lbr_le depth val 0 (by omega)]
      · rename_i hge hlt
        have hgt : idx - depth ≠ 0 := by omega
        simp [hgt]
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .litNat _ _ _, _ | .litStr _, _ => rfl
  | .app f a, depth => by
    simp [VExpr.instantiateRevClosed, VExpr.instantiate1At,
          instantiateRevClosed_singleton val hClosed f depth,
          instantiateRevClosed_singleton val hClosed a depth]
  | .lam n d b bi, depth => by
    simp [VExpr.instantiateRevClosed, VExpr.instantiate1At,
          instantiateRevClosed_singleton val hClosed d depth,
          instantiateRevClosed_singleton val hClosed b (depth + 1)]
  | .forallE n d b bi, depth => by
    simp [VExpr.instantiateRevClosed, VExpr.instantiate1At,
          instantiateRevClosed_singleton val hClosed d depth,
          instantiateRevClosed_singleton val hClosed b (depth + 1)]
  | .letE n ty v b, depth => by
    simp [VExpr.instantiateRevClosed, VExpr.instantiate1At,
          instantiateRevClosed_singleton val hClosed ty depth,
          instantiateRevClosed_singleton val hClosed v depth,
          instantiateRevClosed_singleton val hClosed b (depth + 1)]
  | .proj s i inner, depth => by
    simp [VExpr.instantiateRevClosed, VExpr.instantiate1At,
          instantiateRevClosed_singleton val hClosed inner depth]
  | .mdata inner, depth => by
    simp [VExpr.instantiateRevClosed, VExpr.instantiate1At,
          instantiateRevClosed_singleton val hClosed inner depth]

/-! ### Shared Inline L2 Subst Cache & Expr-Offset Helpers (reused by `spec_131`, `spec_135`, `spec_89`) -/

/-- Inline L2 Subst Cache slot index used by `spec_131`, `spec_135`, and `spec_89` (with `depth = 0`). -/
def r2CacheSlot (e depth : UInt32) : Nat :=
  (((e * 2654435761) ^^^ (depth * 2246822507)) >>> 20).toNat

/-- Inline L2 Subst Cache byte address `0x38000000 + slot * 16`. -/
def r2CacheAddr (e depth : UInt32) : UInt32 :=
  (0x38000000 : UInt32) + ((((e * 2654435761) ^^^ (depth * 2246822507)) >>> 20) <<< 4)

theorem r2CacheAddr_spec (e depth : UInt32) :
    r2CacheSlot e depth < 4096 ∧
    (r2CacheAddr e depth).toNat = 0x38000000 + r2CacheSlot e depth * 16 ∧
    r2CacheAddr e depth = (0x38000000 : UInt32) + UInt32.ofNat (r2CacheSlot e depth * 16) := by
  have h20 : (20 : UInt32).toNat % 32 = 20 := by decide
  have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
  have hSlotLt : r2CacheSlot e depth < 4096 := by
    unfold r2CacheSlot
    rw [UInt32.toNat_shiftRight, h20, Nat.shiftRight_eq_div_pow]
    have := ((e * 2654435761) ^^^ (depth * 2246822507)).toNat_lt
    omega
  have hSh : ((((e * 2654435761) ^^^ (depth * 2246822507)) >>> 20) <<< 4).toNat =
      r2CacheSlot e depth * 16 := by
    rw [UInt32.toNat_shiftLeft, h4, Nat.shiftLeft_eq]
    change (r2CacheSlot e depth * 2 ^ 4) % 2 ^ 32 = r2CacheSlot e depth * 16; omega
  have hBase : (0x38000000 : UInt32).toNat = 0x38000000 := rfl
  have hAddrN : (r2CacheAddr e depth).toNat = 0x38000000 + r2CacheSlot e depth * 16 := by
    unfold r2CacheAddr; rw [UInt32.toNat_add, hBase, hSh]; omega
  have hEq : r2CacheAddr e depth = (0x38000000 : UInt32) + UInt32.ofNat (r2CacheSlot e depth * 16) := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (r2CacheAddr e depth).toNat = ((0x38000000 : UInt32) + UInt32.ofNat (r2CacheSlot e depth * 16)).toNat
    rw [hAddrN, UInt32.toNat_add, hBase, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨hSlotLt, hAddrN, hEq⟩

theorem exprShl5_add_spec {e : UInt32} (he : e.toNat < exprMaxEntries)
    (off : UInt32) (hoff : off.toNat ≤ 28) :
    (e <<< 5) + ((109051904 : UInt32) + off) = exprAddr e + off ∧
    (e <<< 5).toNat + ((109051904 : UInt32) + off).toNat < 2 ^ 32 ∧
    (e <<< 5).toNat + ((109051904 : UInt32) + off).toNat + 4 ≤ Kernel.memSizeBytes := by
  have h5 : (5 : UInt32).toNat % 32 = 5 := by decide
  have hSh : (e <<< 5).toNat = e.toNat * 32 := by
    rw [UInt32.toNat_shiftLeft, h5, Nat.shiftLeft_eq]; unfold exprMaxEntries at he; omega
  have hB : (109051904 : UInt32).toNat = 0x06800000 := rfl
  have hOffN : ((109051904 : UInt32) + off).toNat = 0x06800000 + off.toNat := by
    rw [UInt32.toNat_add, hB]; omega
  have hEq : (e <<< 5) + ((109051904 : UInt32) + off) = exprAddr e + off := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((e <<< 5) + ((109051904 : UInt32) + off)).toNat = (exprAddr e + off).toNat
    rw [UInt32.toNat_add, hSh, hOffN, UInt32.toNat_add, exprAddr_toNat e he]
    unfold exprMaxEntries at he; omega
  refine ⟨hEq, by rw [hSh, hOffN]; unfold exprMaxEntries at he; omega, ?_⟩
  rw [hSh, hOffN]; unfold exprMaxEntries at he; unfold Kernel.memSizeBytes; omega

theorem exprAddr_off_bnd {m : ByteMem} (hmem : Kernel.memSizeBytes ≤ m.sizeBytes)
    {e : UInt32} (he : e.toNat < exprMaxEntries) (off : UInt32) (hoff : off.toNat ≤ 28) :
    (exprAddr e).toNat + off.toNat < 2 ^ 32 ∧ (exprAddr e).toNat + off.toNat + 4 ≤ m.sizeBytes := by
  have ha := exprAddr_toNat e he
  unfold exprMaxEntries at he; unfold Kernel.memSizeBytes at hmem; omega

set_option maxRecDepth 65536 in
/-- Shared tail lemma for inline L2 Subst Cache write `[e, depth, res, epoch]` + return `res`
    (used by `spec_131` and `spec_135`). -/
theorem wp_r2_cache_put {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {roBase : UInt32} {roLen : Nat}
    (C : SubstCtorContract env envV lctx roBase roLen)
    (hRoDisj : roBase.toNat + roLen * 4 ≤ 0x38000000 ∨ 0x38010000 ≤ roBase.toNat)
    {m0 m : ByteMem} {g0 g : Nat → UInt32}
    {A0 : ArenaValid m0 g0 envV lctx} {A : ArenaValid m g envV lctx}
    {e depth res epoch : UInt32} {f : VExpr → Nat → VExpr}
    {loc : Nat → UInt32}
    (hl0 : loc 0 = e) (hl3 : loc 3 = depth) (hl4 : loc 4 = epoch)
    (hl15 : loc 15 = res) (hl16 : loc 16 = r2CacheAddr e depth)
    (hInv : C.inv A) (hExt0 : ArenaExt A0 A) (hSC : SubstCacheValid A epoch f)
    (hBuf0 : BufPreserved m0 m roBase roLen)
    (heV : A.exprValid e) (hresV : A.exprValid res)
    (hresDen : A.denoteExpr res = f (A.denoteExpr e) depth.toNat) :
    WasmWP env
      [.localGet 16, .localGet 0, .i32Store 2 0,
       .localGet 16, .localGet 3, .i32Store 2 4,
       .localGet 16, .localGet 15, .i32Store 2 8,
       .localGet 16, .localGet 4, .i32Store 2 12,
       .localGet 15]
      ⟨loc, g, m, []⟩
      (FuncPost (fun st' =>
        ∃ out, st'.stack = [out] ∧
        ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
          C.inv A' ∧ ArenaExt A0 A' ∧ SubstCacheValid A' epoch f ∧
          BufPreserved m0 st'.mem roBase roLen ∧
          A'.exprValid out ∧ A'.denoteExpr out = f (A.denoteExpr e) depth.toNat)) := by
  have hmem := A.mem_size
  have ⟨hSlotLt, hAddrN, hSlotEq⟩ := r2CacheAddr_spec e depth
  unfold FuncPost
  refine wp_four_stores_32 (tail := [.localGet 15]) hl16 hl0 hl3 hl15 hl4
    (by rw [hAddrN]; unfold Kernel.memSizeBytes at hmem; omega)
    (by rw [hAddrN]; omega) (by rw [hAddrN]; unfold Kernel.memSizeBytes at hmem; omega)
    (by rw [hAddrN]; omega) (by rw [hAddrN]; unfold Kernel.memSizeBytes at hmem; omega)
    (by rw [hAddrN]; omega) (by rw [hAddrN]; unfold Kernel.memSizeBytes at hmem; omega) ?_
  intro m1 m2 m3 m4 hm1 hm2 hm3 hm4
  apply wp_localGet; apply wp_nil
  obtain ⟨hsz4, hNotSC, hSlot0, hSlot4, hSlot8, hOther⟩ :=
    four_stores_subst_cache hmem hSlotLt hAddrN hSlotEq hm1 hm2 hm3 hm4
  let A' : ArenaValid m4 g envV lctx := ArenaValid.of_subst_cache_mod A hsz4 hNotSC (fun _ _ => rfl)
  have hInv' : C.inv A' := C.inv_of_subst_cache A A' hInv rfl rfl hNotSC (fun _ _ => rfl)
  have hExtA : ArenaExt A A' := ⟨fun _ h => ⟨h, rfl⟩, rfl, rfl⟩
  have hSC' : SubstCacheValid A' epoch f :=
    SubstCacheValid.of_write hExtA hSC hSlotLt heV hresV hresDen hSlot0 hSlot4 hSlot8 hOther (fun _ _ _ _ h => h)
  have hBuf' : BufPreserved m0 m4 roBase roLen := fun a ha1 ha2 => by
    rw [hNotSC a (by unfold SubstCacheModRegion; rcases hRoDisj with hL | hR <;> omega)]
    exact hBuf0 a ha1 ha2
  exact ⟨Or.inl rfl, res, by simp [hl15], A', hInv', ArenaExt.trans hExt0 hExtA, hSC', hBuf', hresV, hresDen⟩


end Proofs.SubstRec
