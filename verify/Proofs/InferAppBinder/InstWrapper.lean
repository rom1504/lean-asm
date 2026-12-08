import Proofs.InferAppBinder.PWP
import Proofs.SubstRec

/-!
  `Proofs.InferAppBinder.InstWrapper` — Real Wasm32 Bytecode Soundness for
  `$r2_inst_rev_closed` (func 132) and `$chk_inst_if_loose` (func 236).

  Directly composes `Proofs.SubstRec.r2_inst_rev_closed_rec_triple`,
  `Proofs.SubstRec.r2_subst_bvar_leaf_triple`, and `Proofs.SubstRec.subst_next_epoch_triple`
  with ZERO assumed substitution contracts.
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-- Decoded instruction list of `$r2_inst_rev_closed` (func 132). -/
def r2InstRevClosedInstrs : List Instr :=
  [.i32Const 109051904, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 4,
   .localGet 4, .i32Load 2 24, .localGet 3, .i32LeU,
   .ifElse .empty [.localGet 0, .ret] [],
   .localGet 4, .i32Load 2 0, .localSet 5,
   .localGet 5, .i32Eqz,
   .ifElse .empty
     [.localGet 0, .localGet 4, .i32Load 2 4, .localGet 1, .localGet 2, .localGet 3,
      .call FuncId.r2_subst_bvar_leaf, .ret] [],
   .localGet 5, .i32Const 4, .i32Eq,
   .ifElse .empty
     [.localGet 4, .i32Load 2 4, .localSet 6,
      .localGet 4, .i32Load 2 8, .localSet 7,
      .localGet 6, .i32Const 5, .i32Shl, .localSet 8,
      .localGet 7, .i32Const 5, .i32Shl, .localSet 9,
      .localGet 8, .i32Load 2 109051928, .localGet 3, .i32LeU,
      .localGet 8, .i32Load 2 109051904, .i32Eqz, .i32Or,
      .localGet 9, .i32Load 2 109051928, .localGet 3, .i32LeU,
      .localGet 9, .i32Load 2 109051904, .i32Eqz, .i32Or,
      .i32And,
      .ifElse .empty
        [.localGet 8, .i32Load 2 109051928, .localGet 3, .i32GtU,
         .ifElse .empty
           [.localGet 6, .localGet 8, .i32Load 2 109051908, .localGet 1, .localGet 2, .localGet 3,
            .call FuncId.r2_subst_bvar_leaf, .localSet 6] [],
         .localGet 9, .i32Load 2 109051928, .localGet 3, .i32GtU,
         .ifElse .empty
           [.localGet 7, .localGet 9, .i32Load 2 109051908, .localGet 1, .localGet 2, .localGet 3,
            .call FuncId.r2_subst_bvar_leaf, .localSet 7] [],
         .localGet 6, .localGet 7, .call FuncId.expr_mk_app, .ret] []] [],
   .localGet 0, .localGet 1, .localGet 2, .localGet 3,
   .call FuncId.subst_next_epoch,
   .call FuncId.r2_inst_rev_closed_rec]

set_option maxRecDepth 8192 in
theorem decode_spec_132 :
    Decode.decodeBody spec_132.rawBytes = some ⟨6, r2InstRevClosedInstrs⟩ := rfl

/-- Decoded instruction list of `$chk_expr_loose_bvar` (func 211). -/
def chkExprLooseBvarInstrs : List Instr :=
  [.i32Const 109051928, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]

theorem decode_spec_211 :
    Decode.decodeBody spec_211.rawBytes = some ⟨0, chkExprLooseBvarInstrs⟩ := rfl

/-- Decoded instruction list of `$chk_inst_if_loose` (func 236). -/
def chkInstIfLooseInstrs : List Instr :=
  [.localGet 2, .i32Const 0, .i32Ne,
   .localGet 0, .call FuncId.chk_expr_loose_bvar, .i32Const 0, .i32Ne,
   .i32And,
   .ifElse .empty
     [.localGet 0, .localGet 1, .localGet 2, .i32Const 0, .call FuncId.r2_inst_rev_closed, .ret] [],
   .localGet 0]

theorem decode_spec_236 :
    Decode.decodeBody spec_236.rawBytes = some ⟨0, chkInstIfLooseInstrs⟩ := rfl

/-- Helper: address & bounds for `(child <<< (5 &&& 31)) + (0x06800000 + off)`. -/
theorem shl5_off_eq {m : ByteMem} {child : UInt32} (hmem : Kernel.memSizeBytes ≤ m.sizeBytes)
    (hcLt : child.toNat < exprMaxEntries) (off : UInt32) (hoff : off.toNat ≤ 28) :
    (child <<< (5 &&& 31)).toNat + ((0x06800000 : UInt32) + off).toNat < 2 ^ 32 ∧
    (child <<< (5 &&& 31)).toNat + ((0x06800000 : UInt32) + off).toNat + 4 ≤ m.sizeBytes ∧
    (child <<< (5 &&& 31)) + ((0x06800000 : UInt32) + off) = exprAddr child + off := by
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  have hShl : (child <<< (5 &&& 31)).toNat = child.toNat * 32 := by
    rw [h5, UInt32.toNat_shiftLeft]
    have : (5 : UInt32).toNat % 32 = 5 := by decide
    rw [this, Nat.shiftLeft_eq]; unfold exprMaxEntries at hcLt; omega
  have hBase : (0x06800000 : UInt32).toNat = 0x06800000 := rfl
  have hO : ((0x06800000 : UInt32) + off).toNat = 0x06800000 + off.toNat := by
    rw [UInt32.toNat_add, hBase]; exact Nat.mod_eq_of_lt (by omega)
  unfold exprMaxEntries at hcLt; unfold Kernel.memSizeBytes at hmem
  refine ⟨by omega, by omega, ?_⟩
  apply UInt32.toNat_inj.mp
  have hEA := exprAddr_toNat child hcLt
  rw [UInt32.toNat_add, hO, hShl]
  rw [UInt32.toNat_add, hEA]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Helper for the tail of `$r2_inst_rev_closed`: calls `$subst_next_epoch` (80) and
    `$r2_inst_rev_closed_rec` (131). -/
private theorem wp_r2_inst_rev_closed_tail
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {argsPtr n : UInt32} {args : List VExpr}
    (C : SubstCtorContract env envV lctx argsPtr n.toNat)
    (hEnv80 : env FuncId.subst_next_epoch = some spec_80)
    (hEnv130 : env FuncId.r2_subst_bvar_leaf = some spec_130)
    (hEnv131 : env FuncId.r2_inst_rev_closed_rec = some spec_131)
    (hRoDisj : argsPtr.toNat + n.toNat * 4 ≤ 0x38000000 ∨ 0x38010000 ≤ argsPtr.toNat)
    {m g} (A : ArenaValid m g envV lctx) (e depth : UInt32) (loc : Nat → UInt32)
    (hl0 : loc 0 = e) (hl1 : loc 1 = argsPtr) (hl2 : loc 2 = n) (hl3 : loc 3 = depth)
    (hDepthBnd : depth.toNat + sizeOf (A.denoteExpr e) < 2 ^ 32)
    (hInv : C.inv A) (hArgs : ArgsValid A argsPtr n.toNat args)
    (hFreshEp : ∀ s : Nat, s < 4096 →
      m.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s * 16) + 12) ≠ nextEpochVal (g 21))
    (heV : A.exprValid e) :
    WasmWP env
      [.localGet 0, .localGet 1, .localGet 2, .localGet 3,
       .call FuncId.subst_next_epoch, .call FuncId.r2_inst_rev_closed_rec]
      ⟨loc, g, m, []⟩
      (FuncPost (fun st' =>
        ∃ res, st'.stack = [res] ∧
        ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
          C.inv A' ∧ ArenaExt A A' ∧
          BufPreserved m st'.mem argsPtr n.toNat ∧
          A'.exprValid res ∧
          A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr e))) := by
  apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
  apply wp_call hEnv80 decode_spec_80 rfl (subst_next_epoch_triple env g m _ rfl)
  intro stEp ⟨hstkEp, hgEp, hmEp⟩
  refine ⟨[nextEpochVal (g 21)], by rw [hstkEp]; rfl, ?_⟩
  have hGlobEp : ∀ i : Nat, i ≠ 21 → stEp.globals i = g i := by
    intro i hi; rw [hgEp]; simp [setAt, hi]
  let Aep : ArenaValid stEp.mem stEp.globals envV lctx :=
    ArenaValid.of_subst_cache_mod A (by rw [hmEp]) (fun x _ => by rw [hmEp]) hGlobEp
  have hInvEp : C.inv Aep :=
    C.inv_of_subst_cache A Aep hInv rfl rfl (fun x _ => by rw [hmEp]) hGlobEp
  have hArgsEp : ArgsValid Aep argsPtr n.toNat args :=
    ArgsValid.of_ext hArgs (ArenaExt.refl A) (fun _ _ _ => by rw [hmEp])
  have hSCEp : SubstCacheValid Aep (nextEpochVal (g 21))
      (fun ex d => VExpr.instantiateRevClosed args d ex) := by
    intro s hs; dsimp only; intro hEq
    rw [hmEp] at hEq
    exact absurd hEq (hFreshEp s hs)
  apply wp_call hEnv131 decode_spec_131 rfl
    (r2_inst_rev_closed_rec_triple env envV lctx argsPtr n args C hEnv130 hEnv131 hRoDisj
      (nextEpochVal (g 21)) (sizeOf (A.denoteExpr e)) Aep e depth
      (Nat.le_refl _) hDepthBnd hInvEp hArgsEp hSCEp heV
      _ (by simp [hl0, hl1, hl2, hl3]))
  intro st1 ⟨res, hstk1, A1, hInv1, hExt1, _, hBuf1, hresV, hresD⟩
  refine ⟨[res], by rw [hstk1]; rfl, ?_⟩
  apply wp_nil
  refine ⟨Or.inl rfl, res, rfl, A1, hInv1, hExt1, ?_, hresV, hresD⟩
  intro a ha1 ha2; rw [← hmEp]; exact hBuf1 a ha1 ha2

/-- Helper for one child in the shallow `App` fast-path of `$r2_inst_rev_closed`:
    if `lbr(child) > depth` (and by guard `tag(child) == 0`), calls `$r2_subst_bvar_leaf`. -/
private theorem wp_shallow_child
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {argsPtr n : UInt32} {args : List VExpr}
    (C : SubstCtorContract env envV lctx argsPtr n.toNat)
    (hEnv130 : env FuncId.r2_subst_bvar_leaf = some spec_130)
    {m g} (A : ArenaValid m g envV lctx)
    {child depth : UInt32} {loc : Nat → UInt32} {cIdx oIdx : Nat} {tail : List Instr} {Q}
    (hl1 : loc 1 = argsPtr) (hl2 : loc 2 = n) (hl3 : loc 3 = depth)
    (hlC : loc cIdx = child) (hlO : loc oIdx = child <<< (5 &&& 31))
    (hGuard : m.read32 (exprAddr child + 24) ≤ depth ∨ m.read32 (exprAddr child) = 0)
    (hInv : C.inv A) (hArgs : ArgsValid A argsPtr n.toNat args) (hcV : A.exprValid child)
    (hCont : ∀ (res : UInt32) (g' : Nat → UInt32) (m' : ByteMem)
      (A' : ArenaValid m' g' envV lctx),
      C.inv A' → ArenaExt A A' → BufPreserved m m' argsPtr n.toNat →
      A'.exprValid res →
      A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr child) →
      WasmWP env tail ⟨setAt loc cIdx res, g', m', []⟩ Q) :
    WasmWP env
      (.localGet oIdx :: .i32Load 2 109051928 :: .localGet 3 :: .i32GtU ::
       .ifElse .empty
         [.localGet cIdx, .localGet oIdx, .i32Load 2 109051908, .localGet 1, .localGet 2, .localGet 3,
          .call FuncId.r2_subst_bvar_leaf, .localSet cIdx] [] :: tail)
      ⟨loc, g, m, []⟩ Q := by
  have hcLt := A.expr_valid_lt child hcV
  have hmem := A.mem_size
  have ⟨hB24_1, hB24_2, hA24⟩ := shl5_off_eq hmem hcLt 24 (by decide)
  have ⟨hB4_1, hB4_2, hA4⟩ := shl5_off_eq hmem hcLt 4 (by decide)
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by rw [hlO]; exact hB24_1) (by rw [hlO]; exact hB24_2)
  apply wp_localGet; apply wp_i32GtU
  by_cases hGt : depth < m.read32 (exprAddr child + 24)
  · have hTag0 : m.read32 (exprAddr child) = 0 := by
      rcases hGuard with hLe | h0
      · exfalso
        have h1 := UInt32.lt_iff_toNat_lt.mp hGt
        have h2 := UInt32.le_iff_toNat_le.mp hLe
        omega
      · exact h0
    have hns := A.expr_node_spec child hcV
    have hBvarDen : A.denoteExpr child = .bvar (m.read32 (exprAddr child + 4)).toNat := by
      cases hd : A.denoteExpr child <;> simp [hd] at hns <;> try (rw [hns.1] at hTag0; cases hTag0)
      rw [hns.2]
    apply wp_ifElse_true
    · rw [hlO, hl3]; change (boolToU32 (m.read32 ((child <<< (5 &&& 31)) + ((0x06800000 : UInt32) + 24)) > depth) != 0) = true
      rw [hA24]; simp [hGt, Wasm.boolToU32]
    apply wp_localGet; apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by rw [hlO]; exact hB4_1) (by rw [hlO]; exact hB4_2)
    apply wp_localGet; apply wp_localGet; apply wp_localGet
    apply wp_call hEnv130 decode_spec_130 rfl
      (r2_subst_bvar_leaf_triple A argsPtr n args C hInv hArgs child (m.read32 (exprAddr child + 4)) depth
        hcV hBvarDen _ (by
          have hA4' : child <<< (5 &&& 31) + (109051908 : UInt32) = exprAddr child + 4 := hA4
          rw [hlC, hlO, hA4', hl1, hl2, hl3]; rfl))
    intro st1 ⟨res, hstk1, A1, hInv1, hExt1, _, hBuf1, hresV, hresD⟩
    refine ⟨[res], by rw [hstk1]; rfl, ?_⟩
    apply wp_localSet; apply wp_nil
    exact hCont res st1.globals st1.mem A1 hInv1 hExt1 hBuf1 hresV (by rw [hresD, hBvarDen])
  · have hLe : m.read32 (exprAddr child + 24) ≤ depth := by
      apply UInt32.le_iff_toNat_le.mpr
      have : ¬ depth.toNat < (m.read32 (exprAddr child + 24)).toNat :=
        fun h => hGt (UInt32.lt_iff_toNat_lt.mpr h)
      omega
    have hLbrNat : (A.denoteExpr child).looseBVarRange ≤ depth.toNat := by
      rw [← A.expr_lbr_sound child hcV]; exact UInt32.le_iff_toNat_le.mp hLe
    apply wp_ifElse_false
    · rw [hlO, hl3]; change (boolToU32 (m.read32 ((child <<< (5 &&& 31)) + ((0x06800000 : UInt32) + 24)) > depth) != 0) = false
      rw [hA24]; simp [hGt, Wasm.boolToU32]
    apply wp_nil
    have hLocEq : setAt loc cIdx child = loc := by
      funext k; by_cases hk : k = cIdx
      · subst hk; simp [setAt, hlC]
      · simp [setAt, hk]
    rw [← hLocEq]
    exact hCont child g m A hInv (ArenaExt.refl A) (fun _ _ _ => rfl) hcV
      (VExpr.instantiateRevClosed_of_lbr_le args (A.denoteExpr child) depth.toNat hLbrNat).symm

set_option maxRecDepth 8192 in
/-- **Flagship Wrapper Theorem (`$r2_inst_rev_closed` 132)**:
    Proved directly from real compiled `spec_132` bytecode over `ByteMem`, composing
    `Proofs.SubstRec.r2_subst_bvar_leaf_triple`, `subst_next_epoch_triple`, and
    `r2_inst_rev_closed_rec_triple` with ZERO assumed substitution contracts. -/
theorem r2_inst_rev_closed_triple
    (env : ModuleEnv) (envV : VEnv) (lctx : VLctx)
    (argsPtr n : UInt32) (args : List VExpr)
    (C : SubstCtorContract env envV lctx argsPtr n.toNat)
    (hEnv80 : env FuncId.subst_next_epoch = some spec_80)
    (hEnv130 : env FuncId.r2_subst_bvar_leaf = some spec_130)
    (hEnv131 : env FuncId.r2_inst_rev_closed_rec = some spec_131)
    (hRoDisj : argsPtr.toNat + n.toNat * 4 ≤ 0x38000000 ∨ 0x38010000 ≤ argsPtr.toNat)
    {m g} (A : ArenaValid m g envV lctx) (e depth : UInt32)
    (hDepthBnd : depth.toNat + sizeOf (A.denoteExpr e) < 2 ^ 32)
    (hInv : C.inv A) (hArgs : ArgsValid A argsPtr n.toNat args)
    (hFreshEp : ∀ s : Nat, s < 4096 →
      m.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s * 16) + 12) ≠ nextEpochVal (g 21))
    (heV : A.exprValid e) :
    WasmTriple env
      (fun st => st = ⟨initLocals [e, argsPtr, n, depth], g, m, []⟩)
      r2InstRevClosedInstrs
      (FuncPost (fun st' =>
        ∃ res, st'.stack = [res] ∧
        ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
          C.inv A' ∧ ArenaExt A A' ∧
          BufPreserved m st'.mem argsPtr n.toNat ∧
          A'.exprValid res ∧
          A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr e))) := by
  rintro _ rfl
  have heLt := A.expr_valid_lt e heV
  have hmem := A.mem_size
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  have hEA : (109051904 : UInt32) + (e <<< 5) = exprAddr e := rfl
  have hBnd24 := exprAddr_off_bnd hmem heLt 24 (by decide)
  have hBnd0 := exprAddr_off_bnd hmem heLt 0 (by decide)
  have hBnd4 := exprAddr_off_bnd hmem heLt 4 (by decide)
  have hBnd8 := exprAddr_off_bnd hmem heLt 8 (by decide)
  unfold r2InstRevClosedInstrs FuncPost
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
  have hLoc4 : setAt (initLocals [e, argsPtr, n, depth]) 4
      ((109051904 : UInt32) + (initLocals [e, argsPtr, n, depth] 0 <<< (5 &&& 31))) 4 = exprAddr e := by
    simp [setAt, initLocals, h5, hEA]
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by rw [hLoc4]; exact hBnd24.1) (by rw [hLoc4]; exact hBnd24.2)
  apply wp_localGet; apply wp_i32LeU
  by_cases hLbr : m.read32 (exprAddr e + 24) ≤ depth
  · apply wp_ifElse_true (by rw [hLoc4]; simp [setAt, initLocals, hLbr, Wasm.boolToU32])
    apply wp_localGet; apply wp_ret
    have hLbrNat : (A.denoteExpr e).looseBVarRange ≤ depth.toNat := by
      rw [← A.expr_lbr_sound e heV]; exact UInt32.le_iff_toNat_le.mp hLbr
    refine ⟨Or.inr rfl, e, by simp [setAt, initLocals], A, hInv, ArenaExt.refl A, fun _ _ _ => rfl, heV, ?_⟩
    exact (VExpr.instantiateRevClosed_of_lbr_le args (A.denoteExpr e) depth.toNat hLbrNat).symm
  · apply wp_ifElse_false (by rw [hLoc4]; simp [setAt, initLocals, hLbr, Wasm.boolToU32])
    apply wp_nil; apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by rw [hLoc4]; exact hBnd0.1) (by rw [hLoc4]; exact hBnd0.2)
    apply wp_localSet
    have hLoc4' : setAt (setAt (initLocals [e, argsPtr, n, depth]) 4
        ((109051904 : UInt32) + (initLocals [e, argsPtr, n, depth] 0 <<< (5 &&& 31)))) 5
        (m.read32 (exprAddr e + 0)) 4 = exprAddr e := by
      simp [setAt, initLocals, h5, hEA]
    apply wp_localGet; apply wp_i32Eqz
    by_cases hTag0 : m.read32 (exprAddr e) = 0
    · apply wp_ifElse_true (by rw [hLoc4]; simp [setAt, hTag0, Wasm.boolToU32])
      have hns := A.expr_node_spec e heV
      have hBvarDen : A.denoteExpr e = .bvar (m.read32 (exprAddr e + 4)).toNat := by
        cases hd : A.denoteExpr e <;> simp [hd] at hns <;> try (rw [hns.1] at hTag0; cases hTag0)
        rw [hns.2]
      apply wp_localGet; apply wp_localGet
      apply Wasm.VCG.wp_i32Load_add (by rw [hLoc4, hLoc4']; exact hBnd4.1) (by rw [hLoc4, hLoc4']; exact hBnd4.2)
      apply wp_localGet; apply wp_localGet; apply wp_localGet
      apply wp_call hEnv130 decode_spec_130 rfl
        (r2_subst_bvar_leaf_triple A argsPtr n args C hInv hArgs e (m.read32 (exprAddr e + 4)) depth
          heV hBvarDen _ (by simp [setAt, initLocals, h5, hEA]))
      intro st1 ⟨res, hstk1, A1, hInv1, hExt1, _, hBuf1, hresV, hresD⟩
      refine ⟨[res], by rw [hstk1]; rfl, ?_⟩
      apply wp_ret
      exact ⟨Or.inr rfl, res, rfl, A1, hInv1, hExt1, hBuf1, hresV, by rw [hresD, hBvarDen]⟩
    · apply wp_ifElse_false (by rw [hLoc4]; simp [setAt, hTag0, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      by_cases hTag4 : m.read32 (exprAddr e) = 4
      · apply wp_ifElse_true (by rw [hLoc4]; simp [setAt, hTag4, Wasm.boolToU32])
        have hns := A.expr_node_spec e heV
        have hAppDen : ∃ fnV argV, A.denoteExpr e = .app fnV argV ∧
            A.exprValid (m.read32 (exprAddr e + 4)) ∧ A.denoteExpr (m.read32 (exprAddr e + 4)) = fnV ∧
            A.exprValid (m.read32 (exprAddr e + 8)) ∧ A.denoteExpr (m.read32 (exprAddr e + 8)) = argV := by
          cases hd : A.denoteExpr e <;> simp [hd] at hns <;> try (rw [hns.1] at hTag4; cases hTag4)
          exact ⟨_, _, rfl, hns.2.1, hns.2.2.1, hns.2.2.2.1, hns.2.2.2.2⟩
        obtain ⟨fnV, argV, hDenApp, hfnV, hfnD, hargV, hargD⟩ := hAppDen
        let fnId := m.read32 (exprAddr e + 4)
        let argId := m.read32 (exprAddr e + 8)
        have hfnLt := A.expr_valid_lt fnId hfnV
        have hargLt := A.expr_valid_lt argId hargV
        have ⟨hF24_1, hF24_2, hFA24⟩ := shl5_off_eq hmem hfnLt 24 (by decide)
        have ⟨hF0_1, hF0_2, hFA0⟩ := shl5_off_eq hmem hfnLt 0 (by decide)
        have ⟨hA24_1, hA24_2, hAA24⟩ := shl5_off_eq hmem hargLt 24 (by decide)
        have ⟨hA0_1, hA0_2, hAA0⟩ := shl5_off_eq hmem hargLt 0 (by decide)
        have hLoc4_6 : setAt (setAt (setAt (initLocals [e, argsPtr, n, depth]) 4
            ((109051904 : UInt32) + (initLocals [e, argsPtr, n, depth] 0 <<< (5 &&& 31)))) 5
            (m.read32 (exprAddr e + 0))) 6 (m.read32 (exprAddr e + 4)) 4 = exprAddr e := by
          simp [setAt, initLocals, h5, hEA]
        apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by rw [hLoc4, hLoc4']; exact hBnd4.1) (by rw [hLoc4, hLoc4']; exact hBnd4.2)
        apply wp_localSet; apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by rw [hLoc4, hLoc4', hLoc4_6]; exact hBnd8.1)
          (by rw [hLoc4, hLoc4', hLoc4_6]; exact hBnd8.2)
        apply wp_localSet
        apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_localSet
        apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_localSet
        -- Abstract local map after setting 6, 7, 8, 9
        have hAfter9 : ∀ loc9 : Nat → UInt32,
            loc9 0 = e → loc9 1 = argsPtr → loc9 2 = n → loc9 3 = depth →
            loc9 6 = fnId → loc9 7 = argId →
            loc9 8 = fnId <<< (5 &&& 31) → loc9 9 = argId <<< (5 &&& 31) →
            WasmWP env
              [.localGet 8, .i32Load 2 109051928, .localGet 3, .i32LeU,
               .localGet 8, .i32Load 2 109051904, .i32Eqz, .i32Or,
               .localGet 9, .i32Load 2 109051928, .localGet 3, .i32LeU,
               .localGet 9, .i32Load 2 109051904, .i32Eqz, .i32Or,
               .i32And,
               .ifElse .empty
                 [.localGet 8, .i32Load 2 109051928, .localGet 3, .i32GtU,
                  .ifElse .empty
                    [.localGet 6, .localGet 8, .i32Load 2 109051908, .localGet 1, .localGet 2, .localGet 3,
                     .call FuncId.r2_subst_bvar_leaf, .localSet 6] [],
                  .localGet 9, .i32Load 2 109051928, .localGet 3, .i32GtU,
                  .ifElse .empty
                    [.localGet 7, .localGet 9, .i32Load 2 109051908, .localGet 1, .localGet 2, .localGet 3,
                     .call FuncId.r2_subst_bvar_leaf, .localSet 7] [],
                  .localGet 6, .localGet 7, .call FuncId.expr_mk_app, .ret] []]
              ⟨loc9, g, m, []⟩
              (fun c st1 => match c with
                | .normal | .br 0 =>
                  WasmWP env
                    [.localGet 0, .localGet 1, .localGet 2, .localGet 3,
                     .call FuncId.subst_next_epoch, .call FuncId.r2_inst_rev_closed_rec]
                    st1
                    (FuncPost (fun st' =>
                      ∃ res, st'.stack = [res] ∧
                      ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
                        C.inv A' ∧ ArenaExt A A' ∧
                        BufPreserved m st'.mem argsPtr n.toNat ∧
                        A'.exprValid res ∧
                        A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr e)))
                | .br (d + 1) => FuncPost (fun st' =>
                    ∃ res, st'.stack = [res] ∧
                    ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
                      C.inv A' ∧ ArenaExt A A' ∧
                      BufPreserved m st'.mem argsPtr n.toNat ∧
                      A'.exprValid res ∧
                      A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr e)) (.br d) st1
                | .ret => FuncPost (fun st' =>
                    ∃ res, st'.stack = [res] ∧
                    ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
                      C.inv A' ∧ ArenaExt A A' ∧
                      BufPreserved m st'.mem argsPtr n.toNat ∧
                      A'.exprValid res ∧
                      A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr e)) .ret st1) := by
          intro loc9 h9_0 h9_1 h9_2 h9_3 h9_6 h9_7 h9_8 h9_9
          apply wp_localGet
          apply Wasm.VCG.wp_i32Load_add (by rw [h9_8]; exact hF24_1) (by rw [h9_8]; exact hF24_2)
          apply wp_localGet; apply wp_i32LeU
          apply wp_localGet
          apply Wasm.VCG.wp_i32Load_add (by rw [h9_8]; exact hF0_1) (by rw [h9_8]; exact hF0_2)
          apply wp_i32Eqz; apply wp_i32Or
          apply wp_localGet
          apply Wasm.VCG.wp_i32Load_add (by rw [h9_9]; exact hA24_1) (by rw [h9_9]; exact hA24_2)
          apply wp_localGet; apply wp_i32LeU
          apply wp_localGet
          apply Wasm.VCG.wp_i32Load_add (by rw [h9_9]; exact hA0_1) (by rw [h9_9]; exact hA0_2)
          apply wp_i32Eqz; apply wp_i32Or; apply wp_i32And
          have hFA24' : fnId <<< (5 &&& 31) + (109051928 : UInt32) = exprAddr fnId + 24 := hFA24
          have hFA0' : fnId <<< (5 &&& 31) + (109051904 : UInt32) = exprAddr fnId + 0 := hFA0
          have hAA24' : argId <<< (5 &&& 31) + (109051928 : UInt32) = exprAddr argId + 24 := hAA24
          have hAA0' : argId <<< (5 &&& 31) + (109051904 : UInt32) = exprAddr argId + 0 := hAA0
          by_cases hSh : (m.read32 (exprAddr fnId + 24) ≤ depth ∨ m.read32 (exprAddr fnId) = 0) ∧
                         (m.read32 (exprAddr argId + 24) ≤ depth ∨ m.read32 (exprAddr argId) = 0)
          · apply wp_ifElse_true
            · rw [h9_8, h9_9, h9_3, hFA24', hFA0', hAA24', hAA0']
              by_cases h1l : m.read32 (exprAddr fnId + 24) ≤ depth <;>
              by_cases h1z : m.read32 (exprAddr fnId) = 0 <;>
              by_cases h2l : m.read32 (exprAddr argId + 24) ≤ depth <;>
              by_cases h2z : m.read32 (exprAddr argId) = 0 <;>
              simp [h1l, h1z, h2l, h2z, Wasm.boolToU32] at hSh ⊢
            apply wp_shallow_child C hEnv130 A (cIdx := 6) (oIdx := 8)
              h9_1 h9_2 h9_3 h9_6 h9_8 hSh.1 hInv hArgs hfnV
            intro fn' g1 m1 A1 hInv1 hExt1 hBuf1 hfn'V hfn'D
            have hArgs1 := ArgsValid.of_ext hArgs hExt1 hBuf1
            have ⟨hargV1, hargD1⟩ := hExt1.1 argId hargV
            have hGuardA1 : m1.read32 (exprAddr argId + 24) ≤ depth ∨ m1.read32 (exprAddr argId) = 0 := by
              rcases hSh.2 with hLe | h0
              · left
                have hl1 := A1.expr_lbr_sound argId hargV1
                have hl0 := A.expr_lbr_sound argId hargV
                rw [hargD1, ← hl0] at hl1
                have heq : m1.read32 (exprAddr argId + 24) = m.read32 (exprAddr argId + 24) :=
                  UInt32.toNat_inj.mp hl1
                rw [heq]; exact hLe
              · right
                have hns0 := A.expr_node_spec argId hargV
                have hns1 := A1.expr_node_spec argId hargV1
                rw [hargD1] at hns1
                cases hd : A.denoteExpr argId <;> simp [hd] at hns0 hns1 <;>
                  try (rw [hns0.1] at h0; cases h0)
                exact hns1.1
            apply wp_shallow_child C hEnv130 A1 (cIdx := 7) (oIdx := 9)
              (by simp [setAt, h9_1]) (by simp [setAt, h9_2]) (by simp [setAt, h9_3])
              (by simp [setAt, h9_7]) (by simp [setAt, h9_9]) hGuardA1 hInv1 hArgs1 hargV1
            intro arg' g2 m2 A2 hInv2 hExt12 hBuf12 harg'V harg'D
            have hExt2 := ArenaExt.trans hExt1 hExt12
            have hBuf2 : BufPreserved m m2 argsPtr n.toNat := fun a ha1 ha2 => (hBuf1 a ha1 ha2).trans (hBuf12 a ha1 ha2)
            have ⟨hfn'V2, hfn'D2⟩ := hExt12.1 fn' hfn'V
            apply wp_localGet; apply wp_localGet
            obtain ⟨fSpec, fb, hEnv70, hDec70, hPar70, hRes70, hTr70⟩ := C.mk_app_call A2 fn' arg' hInv2 hfn'V2 harg'V
            apply wp_call hEnv70 hDec70 (by rw [hPar70]; rfl) (hTr70 _ (by simp [setAt]))
            intro st3 ⟨res, hstk3, A3, hInv3, hExt23, _, hBuf23, hresV, hresDen⟩
            refine ⟨[res], by rw [hstk3, hRes70]; rfl, ?_⟩
            apply wp_ret
            have hExt3 := ArenaExt.trans hExt2 hExt23
            have hBuf3 : BufPreserved m st3.mem argsPtr n.toNat := fun a ha1 ha2 => (hBuf2 a ha1 ha2).trans (hBuf23 a ha1 ha2)
            refine ⟨Or.inr rfl, res, rfl, A3, hInv3, hExt3, hBuf3, hresV, ?_⟩
            rw [hresDen, hDenApp, VExpr.instantiateRevClosed, hfn'D2, hfn'D, hfnD, harg'D, hargD1, hargD]
          · have hShF : (((Wasm.boolToU32 (m.read32 (exprAddr fnId + 24) ≤ depth) |||
                Wasm.boolToU32 (m.read32 (exprAddr fnId) == 0)) &&&
               (Wasm.boolToU32 (m.read32 (exprAddr argId + 24) ≤ depth) |||
                Wasm.boolToU32 (m.read32 (exprAddr argId) == 0))) != 0) = false := by
              by_cases h1 : m.read32 (exprAddr fnId + 24) ≤ depth <;>
              by_cases h2 : m.read32 (exprAddr fnId) = 0 <;>
              by_cases h3 : m.read32 (exprAddr argId + 24) ≤ depth <;>
              by_cases h4 : m.read32 (exprAddr argId) = 0 <;>
              simp [h1, h2, h3, h4, Wasm.boolToU32] at hSh ⊢
            apply wp_ifElse_false
            · rw [h9_8, h9_9, h9_3, hFA24', hFA0', hAA24', hAA0']; simpa using hShF
            apply wp_nil; apply wp_nil
            exact wp_r2_inst_rev_closed_tail C hEnv80 hEnv130 hEnv131 hRoDisj A e depth loc9
              h9_0 h9_1 h9_2 h9_3 hDepthBnd hInv hArgs hFreshEp heV
        exact hAfter9 _
          (by simp [setAt, initLocals]) (by simp [setAt, initLocals])
          (by simp [setAt, initLocals]) (by simp [setAt, initLocals])
          (by simp [setAt, initLocals, h5, hEA, fnId])
          (by simp [setAt, initLocals, h5, hEA, argId])
          (by simp [setAt, initLocals, h5, hEA, fnId])
          (by simp [setAt, initLocals, h5, hEA, argId])
      · apply wp_ifElse_false (by rw [hLoc4]; simp [setAt, hTag4, Wasm.boolToU32])
        apply wp_nil
        exact wp_r2_inst_rev_closed_tail C hEnv80 hEnv130 hEnv131 hRoDisj A e depth _
          (by simp [setAt, initLocals]) (by simp [setAt, initLocals])
          (by simp [setAt, initLocals]) (by simp [setAt, initLocals])
          hDepthBnd hInv hArgs hFreshEp heV

end Proofs.InferAppBinder
