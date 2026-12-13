import Proofs.CoreDttSound.InferLet

/-!
  `Proofs.CoreDttSound.InferLetPwpn` — Fuel-Indexed `Wasm.Hoare.PWPn` Soundness for
  `$chk_infer_let` (func 243, `Generated.Decoded.decode_chk_infer_let`), with recursive
  callees (`$infer_type`, `$chk_infer_sort`, `$chk_require_def_eq_types`) bound at fuel `n`
  and realistic below-SP Work Stack B framing (`memAgreeOn m st1.mem 0x3B000000 (g 10).toNat`).
-/

namespace Proofs.CoreDttSound

open Wasm Spec Generated.All Generated.Vertical Generated.Decoded
open Wasm.Hoare (PWPn StatePred CtrlPred write32Raw ByteMem.store32_sizeBytes
  pwpn_nil pwpn_seq pwpn_localGet pwpn_localSet pwpn_globalGet pwpn_globalSet
  pwpn_i32Const pwpn_i32Eqz pwpn_i32GeU pwpn_i32GtU pwpn_i32LtS pwpn_i32Add pwpn_i32Sub
  pwpn_i32And pwpn_i32Shl pwpn_i32Load pwpn_i32Store_raw pwpn_ret pwpn_br pwpn_brIf
  pwpn_block pwpn_ifElse pwpn_loop pwpn_call_raw pwpn_call_same_raw pwpn_mono)
open Wasm.VCG hiding takeResults_one_eq
open Proofs.VerticalCore Proofs.SubstRec Proofs.SubstAbstract Proofs.InferAppBinder

/-- Fuel-indexed callee interface for `$chk_infer_let` (func 243) at callee fuel bound `n`.
    Uses realistic below-SP framing (`memAgreeOn m st1.mem 0x3B000000 (g 10).toNat`) and
    `spFloor` so Work Stack B writes in `[spFloor, 0x3C000000)` never touch caller stack. -/
structure LetOpsN (env : ModuleEnv) (envV : VEnv) (n : Nat) where
  hEnv80  : env FuncId.subst_next_epoch = some spec_80
  hEnv118 : env FuncId.r2_lctx_save = some spec_118
  hEnv120 : env FuncId.r2_lctx_restore = some spec_120
  hEnv130 : env FuncId.r2_subst_bvar_leaf = some spec_130
  hEnv131 : env FuncId.r2_inst_rev_closed_rec = some spec_131
  hEnv132 : env FuncId.r2_inst_rev_closed = some spec_132
  hEnv206 : env FuncId.chk_expr_tag = some spec_206
  hEnv207 : env FuncId.chk_expr_a = some spec_207
  hEnv208 : env FuncId.chk_expr_b = some spec_208
  hEnv209 : env FuncId.chk_expr_c = some spec_209
  hEnv210 : env FuncId.chk_expr_d = some spec_210
  hEnv211 : env FuncId.chk_expr_loose_bvar = some spec_211
  hEnv212 : env FuncId.chk_expr_flags = some spec_212
  hEnv235 : env FuncId.chk_infer_sort = some spec_235
  hEnv236 : env FuncId.chk_inst_if_loose = some spec_236
  hEnv237 : env FuncId.chk_require_def_eq_types = some spec_237
  hEnv239 : env FuncId.chk_lctx_cleanup = some spec_239
  inv : ∀ {m g lctx}, ArenaValid m g envV lctx → Prop
  spFloor : UInt32
  hFloorLo : 0x3B000000 ≤ spFloor.toNat
  inv_wsB : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx : VLctx} (A : ArenaValid m g envV lctx)
    (hsz : m'.sizeBytes = m.sizeBytes) (hg : ∀ k, k ≠ 10 → g' k = g k)
    (hg10 : spFloor.toNat ≤ (g' 10).toNat)
    (hmem : ∀ x : UInt32, (x.toNat < spFloor.toNat ∨ 0x3C000000 ≤ x.toNat) → m'.read8 x = m.read8 x),
    inv A → inv (Proofs.InferAppBinder.ArenaValid.of_workStackB_mod A hsz hg
      (fun x hx => hmem x (Or.elim hx (fun h => Or.inl (by omega)) Or.inr)))
  substCtor : ∀ (lctx : VLctx) (_m0 : ByteMem) (_g0 : Nat → UInt32) (roBase : UInt32) (roLen : Nat),
    SubstCtorContract env envV lctx roBase roLen
  substCtor_init : ∀ {m g lctx} (A : ArenaValid m g envV lctx) (roBase : UInt32) (roLen : Nat),
    inv A → (substCtor lctx m g roBase roLen).inv A
  substCtor_out : ∀ {m0 g0 m1 g1 lctx} (A1 : ArenaValid m1 g1 envV lctx) (roBase : UInt32) (roLen : Nat),
    (substCtor lctx m0 g0 roBase roLen).inv A1 →
    inv A1 ∧ memAgreeOn m0 m1 0x3B000000 (g0 10).toNat ∧ g1 6 = g0 6 ∧ g1 10 = g0 10 ∧ g1 41 = g0 41
  freshEpoch : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ s : Nat, s < 4096 →
      m.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s * 16) + 12) ≠ nextEpochVal (g 21)
  setError_pwp : ∀ (m : ByteMem) (g : Nat → UInt32) (a b c : UInt32),
    ∃ spec body, env FuncId.set_error = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 3 ∧ spec.numResults = 0 ∧
      Proofs.InferAppBinder.PWP env body.instrs ⟨initLocals [a, b, c], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → st1.stack = [] ∧ st1.mem.sizeBytes = m.sizeBytes)
  r2CtxGet_pwp : ∀ (m : ByteMem) (g : Nat → UInt32),
    ∃ spec body, env FuncId.r2_ctx_get = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 0 ∧ spec.numResults = 1 ∧
      Proofs.InferAppBinder.PWP env body.instrs ⟨initLocals [], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem = m ∧ st1.globals = g)
  lctxPushLet_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (nm ty val bi : UInt32), A.exprValid ty → A.exprValid val →
      ∃ spec body, env FuncId.r2_lctx_push = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 4 ∧ spec.numResults = 1 ∧
        Proofs.InferAppBinder.PWP env body.instrs ⟨initLocals [nm, ty, val, bi], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
            st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            (r ≠ 0 →
              r = g 6 + 1 ∧ st1.globals 6 = r ∧ (g 6).toNat + 1 < 2 ^ 32 ∧
              VLctx.find? lctx r = none ∧
              ∃ A1 : ArenaValid st1.mem st1.globals envV
                ({ fvarId := r, type := A.denoteExpr ty, val? := some (A.denoteExpr val) } :: lctx),
                ArenaMono A A1 ∧ inv A1))
  mkFVar_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A → ∀ (fid : UInt32),
    ∃ spec body, env FuncId.expr_mk_fvar = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      Proofs.InferAppBinder.PWP env body.instrs ⟨initLocals [fid], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
          st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
          ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
            ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid r ∧ A1.denoteExpr r = .fvar fid)
  abstract1_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (e fid : UInt32), A.exprValid e →
      ∃ spec body, env FuncId.expr_abstract1 = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 2 ∧ spec.numResults = 1 ∧
        Proofs.InferAppBinder.PWP env body.instrs ⟨initLocals [e, fid], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid r ∧
              A1.denoteExpr r = (A.denoteExpr e).abstract1 fid)
  instantiate1_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (e val : UInt32), A.exprValid e → A.exprValid val →
      ∃ spec body, env FuncId.expr_instantiate1 = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 2 ∧ spec.numResults = 1 ∧
        Proofs.InferAppBinder.PWP env body.instrs ⟨initLocals [e, val], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid r ∧
              A1.denoteExpr r = (A.denoteExpr e).instantiate1 (A.denoteExpr val))
  -- Fuel-`n` recursive callees
  infer_pwpn : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (e : UInt32), A.exprValid e →
      (A.denoteExpr e).looseBVarRange = 0 →
      0x3B000000 ≤ (g 10).toNat → (g 10).toNat ≤ 0x3BFFFFF0 → g 41 = 0 →
      (∀ id : VName, (g 6).toNat < id.toNat → (A.denoteExpr e).occursFVar id = false) →
      ∃ spec body, env FuncId.infer_type = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 1 ∧ spec.numResults = 1 ∧
        PWPn env n body.instrs ⟨initLocals [e], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            r ≠ 0 →
              memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
              st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
              ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
                ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid r ∧ (A1.denoteExpr r).looseBVarRange = 0 ∧
                HasType envV lctx (A.denoteExpr e) (A1.denoteExpr r))
  inferSort_pwpn : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (e : UInt32), A.exprValid e →
      (A.denoteExpr e).looseBVarRange = 0 →
      0x3B000000 ≤ (g 10).toNat → (g 10).toNat ≤ 0x3BFFFFF0 → g 41 = 0 →
      (∀ id : VName, (g 6).toNat < id.toNat → (A.denoteExpr e).occursFVar id = false) →
      PWPn env n chkInferSortInstrs ⟨initLocals [e], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ u, takeResults 1 st1.stack = some [u] →
          toInt32 u ≥ 0 →
            memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ A1.lvlValid u ∧
              HasType envV lctx (A.denoteExpr e) (.sort (A1.denoteLevel u)))
  reqDefEqTy_pwpn : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (t1 t2 : UInt32), A.exprValid t1 → A.exprValid t2 →
      PWPn env n chkRequireDefEqTypesInstrs ⟨initLocals [t1, t2], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          r ≠ 0 →
            memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ IsDefEq envV lctx (A.denoteExpr t1) (A.denoteExpr t2))
  lctxRestore_arena : ∀ {m g lctx0 lctxExt} (Aext : ArenaValid m g envV lctxExt) (m' : ByteMem)
    (lctxBase : UInt32),
    inv Aext →
    m'.sizeBytes = m.sizeBytes →
    (∀ x : UInt32, (x.toNat < 0x2C ∨ 0x38 ≤ x.toNat) → m'.read8 x = m.read8 x) →
    (∀ id : UInt32, id ≠ 0 → id ≤ lctxBase → VLctx.find? lctx0 id = VLctx.find? lctxExt id) →
    lctxBase.toNat ≤ Kernel.lctxMaxEntries →
    ∃ A0 : ArenaValid m' (setAt g 6 lctxBase) envV lctx0,
      A0.exprValid = Aext.exprValid ∧ A0.denoteExpr = Aext.denoteExpr ∧
      A0.lvlValid = Aext.lvlValid ∧ A0.denoteLevel = Aext.denoteLevel ∧
      inv A0

private theorem argsValid_of_mono_agree {m1 m2 : ByteMem} {g1 g2 : Nat → UInt32} {envV : VEnv} {lctx : VLctx}
    {A1 : ArenaValid m1 g1 envV lctx} {A2 : ArenaValid m2 g2 envV lctx}
    (hMono : ArenaMono A1 A2) {hi : Nat} (hAg : memAgreeOn m1 m2 0x3B000000 hi)
    {base : UInt32} {k : Nat} {es : List VExpr}
    (hLo : 0x3B000000 ≤ base.toNat) (hHi : base.toNat + k * 4 ≤ hi) (hHi32 : hi ≤ 0x3C000000)
    (hArgs : ArgsValid A1 base k es) : ArgsValid A2 base k es := by
  refine ⟨hArgs.1, hArgs.2.1, hArgs.2.2.1, fun j hj => ?_⟩
  have hLen := hArgs.1
  have hAddr : (base + UInt32.ofNat (j * 4)).toNat = base.toNat + j * 4 := by
    rw [UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
  have hEq : m2.read32 (base + UInt32.ofNat (j * 4)) = m1.read32 (base + UInt32.ofNat (j * 4)) :=
    (read32_eq_of_memAgreeOn hAg (by omega) (by omega) (by omega)).symm
  rw [hEq]
  have ⟨hv, hd⟩ := hArgs.2.2.2 j hj
  exact ⟨(hMono.1 _ hv).1, (hMono.1 _ hv).2.trans hd⟩

private theorem occursFVar_wrapLet_sub {lets : List (VName × VExpr × VExpr)} {bodyExpr : VExpr}
    {id : VName} (h : (wrapLet lets bodyExpr).occursFVar id = false) :
    (∀ (j : Nat) (hj : j < lets.length),
      (lets[j]'hj).2.1.occursFVar id = false ∧ (lets[j]'hj).2.2.occursFVar id = false) ∧
    bodyExpr.occursFVar id = false := by
  induction lets with
  | nil => exact ⟨(fun j hj => nomatch hj), h⟩
  | cons hd tl ih =>
    rcases hd with ⟨nm, ty, val⟩
    simp only [wrapLet, VExpr.occursFVar, Bool.or_eq_false_iff] at h
    obtain ⟨hTl, hBd⟩ := ih h.2
    refine ⟨fun j hj => ?_, hBd⟩
    cases j with
    | zero => exact h.1
    | succ j' => exact hTl j' (by simpa using hj)

private theorem lbr_wrapLet_sub {lets : List (VName × VExpr × VExpr)} {bodyExpr : VExpr}
    (h : (wrapLet lets bodyExpr).looseBVarRange = 0) :
    (∀ (j : Nat) (hj : j < lets.length),
      (lets[j]'hj).2.1.looseBVarRange ≤ j ∧ (lets[j]'hj).2.2.looseBVarRange ≤ j) ∧
    bodyExpr.looseBVarRange ≤ lets.length := by
  have aux : ∀ (xs : List (VName × VExpr × VExpr)) (d : Nat),
      (wrapLet xs bodyExpr).looseBVarRange ≤ d →
      (∀ (j : Nat) (hj : j < xs.length),
        (xs[j]'hj).2.1.looseBVarRange ≤ d + j ∧ (xs[j]'hj).2.2.looseBVarRange ≤ d + j) ∧
      bodyExpr.looseBVarRange ≤ d + xs.length := by
    intro xs; induction xs with
    | nil => intro d hd; exact ⟨(fun j hj => nomatch hj), hd⟩
    | cons hd tl ih =>
      intro d hle; rcases hd with ⟨nm, ty, val⟩
      simp only [wrapLet, VExpr.looseBVarRange, Nat.max_le] at hle
      have hty : ty.looseBVarRange ≤ d := hle.1.1
      have hval : val.looseBVarRange ≤ d := hle.1.2
      have htl : (wrapLet tl bodyExpr).looseBVarRange ≤ d + 1 := by omega
      obtain ⟨h1, h2⟩ := ih (d + 1) htl
      refine ⟨fun j hj => ?_, by simp only [List.length_cons]; omega⟩
      cases j with
      | zero => exact ⟨hty, hval⟩
      | succ j' =>
        have h' := h1 j' (by simpa using hj)
        exact ⟨Nat.le_trans h'.1 (by omega), Nat.le_trans h'.2 (by omega)⟩
  simpa using aux lets 0 (by omega)

private theorem wrapLet_snoc (xs : List (VName × VExpr × VExpr)) (p : VName × VExpr × VExpr) (b : VExpr) :
    wrapLet (xs ++ [p]) b = wrapLet xs (.letE p.1 p.2.1 p.2.2 b) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih => simp only [List.cons_append, wrapLet, ih]

/-- Fuel-indexed down-loop (`$down`) of `$chk_infer_let` in `Wasm.Hoare.PWPn`. -/
private theorem let_down_loop_pwpn {env : ModuleEnv} {envV : VEnv} {lctx0 : VLctx} {fuelN : Nat}
    (O : LetOpsN env envV fuelN) {m g} (A : ArenaValid m g envV lctx0) (hInv : O.inv A)
    (loc : Nat → UInt32) (root spBase spVals lctxBase n : UInt32)
    (lets : List (VName × VExpr × VExpr)) (bodyExpr : VExpr)
    (hl1 : loc 1 = spBase) (hl2 : loc 2 = spVals) (hl4 : loc 4 = root)
    (hl5 : loc 5 = n) (hl6 : loc 6 = 0)
    (hg6Init : g 6 = lctxBase) (hg41Init : g 41 = 0)
    (hFloorEq : O.spFloor = spBase)
    (hLen : lets.length = n.toNat)
    (hBaseLo : 0x3B000000 ≤ spBase.toNat)
    (hValsEq : spVals.toNat = spBase.toNat + n.toNat * 4)
    (hValsHi : spVals.toNat + n.toNat * 4 ≤ 0x3BFFFFF0)
    (hg10Eq : (g 10).toNat = spVals.toNat + n.toNat * 4)
    (hLctxBnd : lctxBase.toNat + n.toNat < 2 ^ 32)
    (hRootV : A.exprValid root) (hRootCl : (A.denoteExpr root).looseBVarRange = 0)
    (hSzRoot : sizeOf (A.denoteExpr root) < 2 ^ 32)
    (hWrap : A.denoteExpr root = wrapLet lets bodyExpr)
    (hFreshRoot : ∀ id : VName, lctxBase.toNat < id.toNat → (wrapLet lets bodyExpr).occursFVar id = false)
    {tail : List Instr} {Q : CtrlPred}
    (hFail : ∀ s : ByteState, s.stack = [] → Q (.br 0) s)
    (hCont : ∀ {m' g'} (A' : ArenaValid m' g' envV (letSpineLctx lctx0 lctxBase.toNat lets n.toNat))
      (loc' : Nat → UInt32),
      ArenaMono A A' → O.inv A' →
      g' 6 = UInt32.ofNat (lctxBase.toNat + n.toNat) → g' 10 = g 10 → g' 41 = 0 →
      (∀ k, k ≠ 4 → k ≠ 6 → k ≠ 7 → k ≠ 8 → k ≠ 9 → k ≠ 10 → loc' k = loc k) →
      A'.exprValid (loc' 4) → A'.denoteExpr (loc' 4) = bodyExpr →
      sizeOf bodyExpr ≤ sizeOf (A.denoteExpr root) →
      ArgsValid A' spBase n.toNat
        ((List.range n.toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) →
      (∀ (j : Nat) (hj : j < n.toNat),
        let fvE := m'.read32 (spBase + (UInt32.ofNat j <<< (2 &&& 31)))
        let valE := m'.read32 (spVals + (UInt32.ofNat j <<< (2 &&& 31)))
        let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
        A'.exprValid fvE ∧ A'.denoteExpr fvE = .fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)) ∧
        A'.exprValid valE ∧ A'.denoteExpr valE = VExpr.instantiateRevClosed fvs 0 (lets[j]'(by omega)).2.2 ∧
        (A'.denoteExpr valE).looseBVarRange = 0) →
      (∀ (j : Nat) (hj : j < lets.length),
        let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
        let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
        let tyI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hj).2.1
        let valI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hj).2.2
        VLctx.find? (letSpineLctx lctx0 lctxBase.toNat lets j) fid = none ∧
        (∃ u : VLevel, HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) tyI (.sort u)) ∧
        HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) valI tyI) →
      PWPn env (fuelN + 1) tail ⟨loc', g', m', []⟩ Q) :
    PWPn env (fuelN + 1)
      (.block .empty
        [.loop .empty
          [.localGet 6, .localGet 5, .i32GeU, .brIf 1,
           .localGet 4, .call FuncId.chk_expr_b, .localGet 1, .localGet 6,
           .call FuncId.chk_inst_if_loose, .localSet 7, .localGet 7, .i32Eqz, .brIf 2,
           .localGet 4, .call FuncId.chk_expr_c, .localGet 1, .localGet 6,
           .call FuncId.chk_inst_if_loose, .localSet 8, .localGet 8, .i32Eqz, .brIf 2,
           .globalGet 41, .i32Eqz,
           .ifElse .empty
             [.localGet 7, .call FuncId.chk_infer_sort, .i32Const 0, .i32LtS, .brIf 3,
              .localGet 8, .call FuncId.infer_type, .localSet 9, .localGet 9, .i32Eqz, .brIf 3,
              .localGet 9, .localGet 7, .call FuncId.chk_require_def_eq_types, .i32Eqz, .brIf 3] [],
           .localGet 4, .call FuncId.chk_expr_a, .localGet 7, .localGet 8, .i32Const 0,
           .call FuncId.r2_lctx_push, .localSet 10, .localGet 10, .i32Eqz, .brIf 2,
           .localGet 1, .localGet 6, .i32Const 2, .i32Shl, .i32Add,
           .localGet 10, .call FuncId.expr_mk_fvar, .i32Store 2 0,
           .localGet 2, .localGet 6, .i32Const 2, .i32Shl, .i32Add, .localGet 8, .i32Store 2 0,
           .localGet 4, .call FuncId.chk_expr_d, .localSet 4,
           .localGet 6, .i32Const 1, .i32Add, .localSet 6, .br 0]] :: tail)
      ⟨loc, g, m, []⟩ Q := by
  have hLbrSub := lbr_wrapLet_sub (by rw [← hWrap]; exact hRootCl)
  let Inv : StatePred := fun s =>
    s.stack = [] ∧ s.globals 10 = g 10 ∧ s.globals 41 = 0 ∧
    (∀ k, k ≠ 4 → k ≠ 6 → k ≠ 7 → k ≠ 8 → k ≠ 9 → k ≠ 10 → s.locals k = loc k) ∧
    (s.locals 6).toNat ≤ n.toNat ∧
    s.globals 6 = UInt32.ofNat (lctxBase.toNat + (s.locals 6).toNat) ∧
    ∃ A1 : ArenaValid s.mem s.globals envV (letSpineLctx lctx0 lctxBase.toNat lets (s.locals 6).toNat),
      ArenaMono A A1 ∧ O.inv A1 ∧ A1.exprValid (s.locals 4) ∧
      sizeOf (A1.denoteExpr (s.locals 4)) ≤ sizeOf (A.denoteExpr root) ∧
      A1.denoteExpr (s.locals 4) = wrapLet (lets.drop (s.locals 6).toNat) bodyExpr ∧
      ArgsValid A1 spBase (s.locals 6).toNat
        ((List.range (s.locals 6).toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) ∧
      (∀ (j : Nat) (hj : j < (s.locals 6).toNat) (hjN : j < n.toNat),
        let fvE := s.mem.read32 (spBase + (UInt32.ofNat j <<< (2 &&& 31)))
        let valE := s.mem.read32 (spVals + (UInt32.ofNat j <<< (2 &&& 31)))
        let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
        A1.exprValid fvE ∧ A1.denoteExpr fvE = .fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)) ∧
        A1.exprValid valE ∧ A1.denoteExpr valE = VExpr.instantiateRevClosed fvs 0 (lets[j]'(by omega)).2.2 ∧
        (A1.denoteExpr valE).looseBVarRange = 0) ∧
      (∀ (j : Nat) (hj : j < (s.locals 6).toNat) (hjL : j < lets.length),
        let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
        let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
        let tyI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hjL).2.1
        let valI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hjL).2.2
        VLctx.find? (letSpineLctx lctx0 lctxBase.toNat lets j) fid = none ∧
        (∃ u : VLevel, HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) tyI (.sort u)) ∧
        HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) valI tyI)
  apply pwpn_block
  refine pwpn_loop Inv ?_ ?_
  · have hl60 : (loc 6).toNat = 0 := by rw [hl6]; rfl
    refine ⟨rfl, rfl, hg41Init, fun _ _ _ _ _ _ _ => rfl, by rw [hl60]; exact Nat.zero_le _,
      by rw [hl60, Nat.add_zero, UInt32.ofNat_toNat]; exact hg6Init, ?_⟩
    have hEq0 : letSpineLctx lctx0 lctxBase.toNat lets (loc 6).toNat = lctx0 := by rw [hl60]; rfl
    dsimp only; rw [hEq0]
    refine ⟨A, ArenaMono.refl A, hInv, by rw [hl4]; exact hRootV, by rw [hl4]; exact Nat.le_refl _,
      by rw [hl4, hl60, List.drop_zero]; exact hWrap,
      ⟨by rw [hl60]; rfl, by omega, by unfold Kernel.memSizeBytes; omega, fun _ hj => by rw [hl60] at hj; cases hj⟩,
      fun _ hj => by rw [hl60] at hj; omega, fun _ hj => by rw [hl60] at hj; omega⟩
  · intro s ⟨hstk, hg10, hg41, hlocK, hiLe, hg6, A1, hExt1, hInv1, hcurV, hcurSz, hcurD, hArgs, hSlots, hSteps⟩
    rcases s with ⟨sloc, sglob, smem, sstk⟩
    dsimp only at hstk hg10 hg41 hlocK hiLe hg6 hcurV hcurSz hcurD hArgs hSlots hSteps; subst hstk
    have hl1' : sloc 1 = spBase := by rw [hlocK 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl1]
    have hl2' : sloc 2 = spVals := by rw [hlocK 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl2]
    have hl5' : sloc 5 = n := by rw [hlocK 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl5]
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32GeU; apply pwpn_brIf
    · intro hGe
      have hiEq : (sloc 6).toNat = n.toNat := by
        rw [hl5'] at hGe; simp [Wasm.boolToU32] at hGe
        have := UInt32.le_iff_toNat_le.mp hGe; omega
      have hDone : ∀ (k : Nat) (_ : k = (sloc 6).toNat) (_ : k = n.toNat)
          (A1' : ArenaValid smem sglob envV (letSpineLctx lctx0 lctxBase.toNat lets k)),
          ArenaMono A A1' → O.inv A1' → A1'.exprValid (sloc 4) →
          sizeOf (A1'.denoteExpr (sloc 4)) ≤ sizeOf (A.denoteExpr root) →
          A1'.denoteExpr (sloc 4) = wrapLet (lets.drop k) bodyExpr →
          ArgsValid A1' spBase k ((List.range k).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) →
          (∀ (j : Nat) (hj : j < k) (hjN : j < n.toNat),
            let fvE := smem.read32 (spBase + (UInt32.ofNat j <<< (2 &&& 31)))
            let valE := smem.read32 (spVals + (UInt32.ofNat j <<< (2 &&& 31)))
            let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
            A1'.exprValid fvE ∧ A1'.denoteExpr fvE = .fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)) ∧
            A1'.exprValid valE ∧ A1'.denoteExpr valE = VExpr.instantiateRevClosed fvs 0 (lets[j]'(by omega)).2.2 ∧
            (A1'.denoteExpr valE).looseBVarRange = 0) →
          (∀ (j : Nat) (hj : j < k) (hjL : j < lets.length),
            let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
            let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
            let tyI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hjL).2.1
            let valI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hjL).2.2
            VLctx.find? (letSpineLctx lctx0 lctxBase.toNat lets j) fid = none ∧
            (∃ u : VLevel, HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) tyI (.sort u)) ∧
            HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) valI tyI) →
          PWPn env (fuelN + 1) tail ⟨sloc, sglob, smem, []⟩ Q := by
        intro k _ hkEq A1' hE1' hI1' hV1' hSz1' hD1' hAr1' hSl1' hSt1'
        subst hkEq; rw [List.drop_eq_nil_of_le (by omega)] at hD1'; simp only [wrapLet] at hD1'
        exact hCont A1' sloc hE1' hI1' (by rw [← hiEq]; exact hg6) hg10 hg41 hlocK hV1' hD1'
          (by rw [← hD1']; exact hSz1') hAr1' (fun j hj => hSl1' j hj (by omega))
          (fun j hj => hSt1' j (by omega) hj)
      exact hDone (sloc 6).toNat rfl hiEq A1 hExt1 hInv1 hcurV hcurSz hcurD hArgs hSlots hSteps
    · intro hLt
      have hiStrict : (sloc 6).toNat < n.toNat := by rw [hl5'] at hLt; simp [Wasm.boolToU32] at hLt; exact hLt
      have hDrop : lets.drop (sloc 6).toNat = lets[(sloc 6).toNat]'(by omega) :: lets.drop ((sloc 6).toNat + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hns := A1.expr_node_spec (sloc 4) hcurV
      rw [hcurD, hDrop] at hns; simp only [wrapLet] at hns
      obtain ⟨_, haD, hbV, hbD, hcV, hcD, hdV, hdD⟩ := hns
      have hSzB : sizeOf (A1.denoteExpr (smem.read32 (exprAddr (sloc 4) + 8))) < 2 ^ 32 := by
        rw [hbD]; have hlt : sizeOf (lets[(sloc 6).toNat]'(by omega)).2.1 < sizeOf (A1.denoteExpr (sloc 4)) := by
          rw [hcurD, hDrop]; rcases lets[(sloc 6).toNat]'(by omega) with ⟨_, _, _⟩; simp [wrapLet]; omega
        exact Nat.lt_of_lt_of_le hlt (Nat.le_trans hcurSz (Nat.le_of_lt hSzRoot))
      have hSzC : sizeOf (A1.denoteExpr (smem.read32 (exprAddr (sloc 4) + 12))) < 2 ^ 32 := by
        rw [hcD]; have hlt : sizeOf (lets[(sloc 6).toNat]'(by omega)).2.2 < sizeOf (A1.denoteExpr (sloc 4)) := by
          rw [hcurD, hDrop]; rcases lets[(sloc 6).toNat]'(by omega) with ⟨_, _, _⟩; simp [wrapLet]; omega
        exact Nat.lt_of_lt_of_le hlt (Nat.le_trans hcurSz (Nat.le_of_lt hSzRoot))
      let lctxK := letSpineLctx lctx0 lctxBase.toNat lets (sloc 6).toNat
      let fvsK := (List.range (sloc 6).toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))
      have hfvsCl : ∀ x ∈ fvsK, x.looseBVarRange = 0 := by
        intro x hx; simp only [fvsK, List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
      have hSpAg : (sglob 10).toNat = spVals.toNat + n.toNat * 4 := by rw [hg10]; exact hg10Eq
      -- 1. `ty := chk_inst_if_loose (chk_expr_b cur) spBase i`
      apply pwpn_localGet
      refine pwpn_call_raw O.hEnv208 decode_spec_208 rfl ?_
      refine (exprField_pwp A1 hcurV 8 (by decide) ?_).to_pwpn fuelN
      intro _ resB htrB; simp only [spec_208, takeResults, Option.some.injEq] at htrB; rw [← htrB]
      simp only [List.cons_append, List.nil_append]
      let rB := smem.read32 (exprAddr (sloc 4) + 8)
      apply pwpn_localGet; apply pwpn_localGet
      let CB := O.substCtor lctxK smem sglob spBase (sloc 6).toNat
      refine pwpn_call_raw O.hEnv236 decode_spec_236 rfl ?_
      rw [hl1']; simp only [List.nil_append, List.cons_append]
      refine ((Proofs.InferAppBinder.PWP.of_wp (chk_inst_if_loose_triple env envV lctxK spBase (sloc 6) fvsK CB
        O.hEnv80 O.hEnv130 O.hEnv131 O.hEnv132 O.hEnv211 (Or.inr (by omega)) A1 rB
        hSzB (O.substCtor_init A1 spBase (sloc 6).toNat hInv1) hArgs
        (O.freshEpoch A1 hInv1) hbV _ rfl)).to_pwpn fuelN).weaken ?_
      intro cTy stTy ⟨_, rTy, hstkTy, ATy, hCTy, hExtTy, _, hTyV, hTyD⟩ hokTy resTy htrTy
      rw [hstkTy] at htrTy; simp only [spec_236, takeResults, Option.some.injEq] at htrTy; rw [← htrTy]
      obtain ⟨hInvTy, hwsTy, hg6Ty, hg10Ty, hg41Ty⟩ := O.substCtor_out ATy spBase (sloc 6).toNat hCTy
      have hMonoTy := ArenaMono.of_arenaExt hExtTy; rw [hbD] at hTyD
      apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
      · intro _; exact hFail _ rfl
      · intro _
        -- 2. `val := chk_inst_if_loose (chk_expr_c cur) spBase i`
        apply pwpn_localGet
        refine pwpn_call_raw O.hEnv209 decode_spec_209 rfl ?_
        simp only [setAt, show (4 == 7) = false by decide, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        have hcurVTy : ATy.exprValid (sloc 4) := (hMonoTy.1 _ hcurV).1
        refine (exprField_pwp ATy hcurVTy 12 (by decide) ?_).to_pwpn fuelN
        intro _ resC htrC; simp only [spec_209, takeResults, Option.some.injEq] at htrC; rw [← htrC]
        simp only [List.cons_append, List.nil_append]
        let rC := stTy.mem.read32 (exprAddr (sloc 4) + 12)
        have hnsTy := ATy.expr_node_spec (sloc 4) hcurVTy
        rw [(hMonoTy.1 _ hcurV).2, hcurD, hDrop] at hnsTy; simp only [wrapLet] at hnsTy
        obtain ⟨_, _, _, _, hrCV, hrCD, _, _⟩ := hnsTy
        apply pwpn_localGet; apply pwpn_localGet
        let CC := O.substCtor lctxK stTy.mem stTy.globals spBase (sloc 6).toNat
        have hArgsTy : ArgsValid ATy spBase (sloc 6).toNat fvsK :=
          argsValid_of_mono_agree hMonoTy hwsTy hBaseLo (by omega) (by omega) hArgs
        refine pwpn_call_raw O.hEnv236 decode_spec_236 rfl ?_
        simp only [setAt, show (1 == 7) = false by decide, show (6 == 7) = false by decide,
          Bool.false_eq_true, ↓reduceIte, hl1', List.nil_append, List.cons_append]
        refine ((Proofs.InferAppBinder.PWP.of_wp (chk_inst_if_loose_triple env envV lctxK spBase (sloc 6) fvsK CC
          O.hEnv80 O.hEnv130 O.hEnv131 O.hEnv132 O.hEnv211 (Or.inr (by omega)) ATy rC
          (by rw [hrCD, ← hcD]; exact hSzC) (O.substCtor_init ATy spBase (sloc 6).toNat hInvTy) hArgsTy
          (O.freshEpoch ATy hInvTy) hrCV _ rfl)).to_pwpn fuelN).weaken ?_
        intro cVal stVal ⟨_, rVal, hstkVal, AVal, hCVal, hExtVal, _, hValV, hValD⟩ hokVal resVal htrVal
        rw [hstkVal] at htrVal; simp only [spec_236, takeResults, Option.some.injEq] at htrVal; rw [← htrVal]
        obtain ⟨hInvVal, hwsVal, hg6Val, hg10Val, hg41Val⟩ := O.substCtor_out AVal spBase (sloc 6).toNat hCVal
        have hMonoVal := ArenaMono.of_arenaExt hExtVal; rw [hrCD] at hValD
        apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
        · intro _; exact hFail _ rfl
        · intro _
          -- 3. `g 41 == 0`: `chk_infer_sort ty`, `t2 := infer_type val`, `chk_require_def_eq_types t2 ty`
          apply pwpn_globalGet; apply pwpn_i32Eqz; apply pwpn_ifElse
          · intro _
            have hg10V : stVal.globals 10 = g 10 := hg10Val.trans (hg10Ty.trans hg10)
            have hg6V : stVal.globals 6 = UInt32.ofNat (lctxBase.toNat + (sloc 6).toNat) :=
              hg6Val.trans (hg6Ty.trans hg6)
            have hg41V : stVal.globals 41 = 0 := hg41Val.trans (hg41Ty.trans hg41)
            have hTyV2 : AVal.exprValid rTy := (hMonoVal.1 _ hTyV).1
            have hTyD2 : AVal.denoteExpr rTy = VExpr.instantiateRevClosed fvsK 0 (lets[(sloc 6).toNat]'(by omega)).2.1 :=
              (hMonoVal.1 _ hTyV).2.trans hTyD
            have hTyCl : (AVal.denoteExpr rTy).looseBVarRange = 0 := by
              rw [hTyD2]; have h1 := lbr_instantiateRevClosed_le fvsK hfvsCl (lets[(sloc 6).toNat]'(by omega)).2.1 0
              have h2 := (hLbrSub.1 (sloc 6).toNat (by omega)).1
              simp only [fvsK, List.length_map, List.length_range] at h1
              rw [Nat.sub_eq_zero_of_le h2] at h1; exact Nat.eq_zero_of_le_zero h1
            have hValCl : (AVal.denoteExpr rVal).looseBVarRange = 0 := by
              rw [hValD]; have h1 := lbr_instantiateRevClosed_le fvsK hfvsCl (lets[(sloc 6).toNat]'(by omega)).2.2 0
              have h2 := (hLbrSub.1 (sloc 6).toNat (by omega)).2
              simp only [fvsK, List.length_map, List.length_range] at h1
              rw [Nat.sub_eq_zero_of_le h2] at h1; exact Nat.eq_zero_of_le_zero h1
            have hFvsFresh : ∀ id : VName, (stVal.globals 6).toNat < id.toNat →
                ∀ x ∈ fvsK, x.occursFVar id = false := by
              intro id hid x hx; simp only [fvsK, List.mem_map, List.mem_range] at hx
              rcases hx with ⟨j, hj, rfl⟩; simp only [VExpr.occursFVar, beq_eq_false_iff_ne]
              intro heq; have h1 := congrArg UInt32.toNat heq
              rw [hg6V, ofNat_toNat_lt (by omega)] at hid; rw [ofNat_toNat_lt (by omega)] at h1; omega
            have hTyFresh : ∀ id : VName, (stVal.globals 6).toNat < id.toNat →
                (AVal.denoteExpr rTy).occursFVar id = false := by
              intro id hid; rw [hTyD2]
              have hid0 : lctxBase.toNat < id.toNat := by rw [hg6V, ofNat_toNat_lt (by omega)] at hid; omega
              exact occursFVar_instantiateRevClosed_fvars id fvsK (hFvsFresh id hid) _ 0
                ((occursFVar_wrapLet_sub (hFreshRoot id hid0)).1 (sloc 6).toNat (by omega)).1
            have hValFresh : ∀ id : VName, (stVal.globals 6).toNat < id.toNat →
                (AVal.denoteExpr rVal).occursFVar id = false := by
              intro id hid; rw [hValD]
              have hid0 : lctxBase.toNat < id.toNat := by rw [hg6V, ofNat_toNat_lt (by omega)] at hid; omega
              exact occursFVar_instantiateRevClosed_fvars id fvsK (hFvsFresh id hid) _ 0
                ((occursFVar_wrapLet_sub (hFreshRoot id hid0)).1 (sloc 6).toNat (by omega)).2
            apply pwpn_localGet
            simp only [setAt, show (7 == 8) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
            refine pwpn_call_raw O.hEnv235 decode_spec_235 rfl ?_
            refine (O.inferSort_pwpn AVal hInvVal rTy hTyV2 hTyCl (by rw [hg10V]; omega) (by rw [hg10V]; omega)
              hg41V hTyFresh).weaken ?_
            intro cS stS hS hokS resS htrS
            simp only [spec_235] at htrS; obtain ⟨uId, rfl⟩ := takeResults_one_eq htrS
            have hSOk := hS hokS uId htrS
            simp only [List.cons_append, List.nil_append]
            apply pwpn_i32Const; apply pwpn_i32LtS; apply pwpn_brIf
            · intro _; exact hFail _ rfl
            · intro hGe0
              have huGe0 : toInt32 uId ≥ 0 := by
                simp only [Wasm.boolToU32] at hGe0
                by_cases hlt : toInt32 uId < toInt32 0
                · simp [hlt] at hGe0
                · have hz : toInt32 0 = 0 := rfl; omega
              obtain ⟨hwsS, hg6S, hg10S, hg41S, AS, hMonoS, hInvS, huV, hTySort⟩ := hSOk huGe0
              have hValVS : AS.exprValid rVal := (hMonoS.1 _ hValV).1
              have hValDS : AS.denoteExpr rVal = AVal.denoteExpr rVal := (hMonoS.1 _ hValV).2
              apply pwpn_localGet
              simp only [setAt, beq_self_eq_true, ↓reduceIte]
              obtain ⟨spIn, bIn, hEIn, hDIn, hPIn, hRIn, hInf⟩ := O.infer_pwpn AS hInvS rVal hValVS
                (by rw [hValDS]; exact hValCl) (by rw [hg10S, hg10V]; omega) (by rw [hg10S, hg10V]; omega)
                (hg41S.trans hg41V) (fun id hid => by rw [hValDS]; exact hValFresh id (by rw [← hg6S]; exact hid))
              refine pwpn_call_raw hEIn hDIn (by rw [hPIn]; rfl) ?_
              refine hInf.weaken ?_
              intro cIn stIn hIn hokIn resIn htrIn
              rw [hRIn] at htrIn; obtain ⟨t2, rfl⟩ := takeResults_one_eq htrIn
              have hInOk := hIn hokIn t2 htrIn
              simp only [List.cons_append, List.nil_append]
              apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
              · intro _; exact hFail _ rfl
              · intro ht2Nz
                have ht2Ne : t2 ≠ 0 := by
                  simp only [setAt, beq_self_eq_true, ↓reduceIte, Wasm.boolToU32] at ht2Nz
                  intro h; subst h; simp at ht2Nz
                obtain ⟨hwsIn, hg6In, hg10In, hg41In, AIn, hMonoIn, hInvIn, ht2V, _, hValHasTy⟩ := hInOk ht2Ne
                have hTyVIn : AIn.exprValid rTy := (hMonoIn.1 _ (hMonoS.1 _ hTyV2).1).1
                apply pwpn_localGet; apply pwpn_localGet
                simp only [setAt, show (7 == 9) = false by decide, show (7 == 8) = false by decide,
                  Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
                refine pwpn_call_raw O.hEnv237 decode_spec_237 rfl ?_
                refine (O.reqDefEqTy_pwpn AIn hInvIn t2 rTy ht2V hTyVIn).weaken ?_
                intro cD stD hD hokD resD htrD
                simp only [spec_237] at htrD; obtain ⟨rD, rfl⟩ := takeResults_one_eq htrD
                have hDOk := hD hokD rD htrD
                simp only [List.cons_append, List.nil_append]
                apply pwpn_i32Eqz; apply pwpn_brIf
                · intro _; exact hFail _ rfl
                · intro hrDNz
                  have hrDNe : rD ≠ 0 := by
                    simp only [Wasm.boolToU32] at hrDNz; intro h; subst h; simp at hrDNz
                  obtain ⟨hwsD, hg6D, hg10D, hg41D, AD, hMonoD, hInvD, hDeq⟩ := hDOk hrDNe
                  apply pwpn_nil
                  -- 4. Push to lctx, store `(fv, val)` to Work Stack B, advance `cur := chk_expr_d cur; i := i + 1`
                  have hMono1D : ArenaMono A1 AD :=
                    ArenaMono.trans hMonoTy (ArenaMono.trans hMonoVal (ArenaMono.trans hMonoS (ArenaMono.trans hMonoIn hMonoD)))
                  have hws1D : memAgreeOn smem stD.mem 0x3B000000 (g 10).toNat := by
                    have h1 : memAgreeOn smem stTy.mem 0x3B000000 (g 10).toNat := by rw [← hg10]; exact hwsTy
                    have h2 : memAgreeOn stTy.mem stVal.mem 0x3B000000 (g 10).toNat := by rw [← hg10, ← hg10Ty]; exact hwsVal
                    have h3 : memAgreeOn stVal.mem stS.mem 0x3B000000 (g 10).toNat := by rw [← hg10V]; exact hwsS
                    have h4 : memAgreeOn stS.mem stIn.mem 0x3B000000 (g 10).toNat := by rw [← hg10V, ← hg10S]; exact hwsIn
                    have h5 : memAgreeOn stIn.mem stD.mem 0x3B000000 (g 10).toNat := by rw [← hg10V, ← hg10S, ← hg10In]; exact hwsD
                    exact memAgreeOn_trans h1 (memAgreeOn_trans h2 (memAgreeOn_trans h3 (memAgreeOn_trans h4 h5)))
                  have hcurVD : AD.exprValid (sloc 4) := (hMono1D.1 _ hcurV).1
                  have hTyVD : AD.exprValid rTy := (hMonoD.1 _ hTyVIn).1
                  have hValVD : AD.exprValid rVal := (hMonoD.1 _ (hMonoIn.1 _ hValVS).1).1
                  have hTyDD : AD.denoteExpr rTy = VExpr.instantiateRevClosed fvsK 0 (lets[(sloc 6).toNat]'(by omega)).2.1 :=
                    (hMonoD.1 _ hTyVIn).2.trans ((hMonoIn.1 _ (hMonoS.1 _ hTyV2).1).2.trans ((hMonoS.1 _ hTyV2).2.trans hTyD2))
                  have hValDD : AD.denoteExpr rVal = VExpr.instantiateRevClosed fvsK 0 (lets[(sloc 6).toNat]'(by omega)).2.2 :=
                    (hMonoD.1 _ (hMonoIn.1 _ hValVS).1).2.trans ((hMonoIn.1 _ hValVS).2.trans (hValDS.trans hValD))
                  have hTySort' : HasType envV lctxK (VExpr.instantiateRevClosed fvsK 0 (lets[(sloc 6).toNat]'(by omega)).2.1) (.sort (AS.denoteLevel uId)) := by
                    rw [← hTyD2]; exact hTySort
                  have hValHasTy' : HasType envV lctxK (VExpr.instantiateRevClosed fvsK 0 (lets[(sloc 6).toNat]'(by omega)).2.2)
                      (VExpr.instantiateRevClosed fvsK 0 (lets[(sloc 6).toNat]'(by omega)).2.1) := by
                    have hTyEqIn : AIn.denoteExpr rTy = VExpr.instantiateRevClosed fvsK 0 (lets[(sloc 6).toNat]'(by omega)).2.1 :=
                      (hMonoIn.1 _ (hMonoS.1 _ hTyV2).1).2.trans ((hMonoS.1 _ hTyV2).2.trans hTyD2)
                    rw [hValDS, hValD] at hValHasTy; rw [hTyEqIn] at hDeq
                    exact HasType.conv hValHasTy hDeq hTySort'
                  -- Push step
                  apply pwpn_localGet
                  simp only [setAt, show (4 == 9) = false by decide, show (4 == 8) = false by decide,
                    show (4 == 7) = false by decide, Bool.false_eq_true, ↓reduceIte]
                  refine pwpn_call_raw O.hEnv207 decode_spec_207 rfl ?_
                  refine (exprField_pwp AD hcurVD 4 (by decide) ?_).to_pwpn fuelN
                  intro _ resA htrA; simp only [spec_207, takeResults, Option.some.injEq] at htrA; rw [← htrA]
                  simp only [List.cons_append, List.nil_append]
                  apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const
                  simp only [setAt, show (7 == 9) = false by decide, show (7 == 8) = false by decide,
                    show (8 == 9) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
                  obtain ⟨spP, bP, hEP, hDP, hPP, hRP, hPush⟩ := O.lctxPushLet_pwp AD hInvD (stD.mem.read32 (exprAddr (sloc 4) + 4)) rTy rVal 0 hTyVD hValVD
                  refine pwpn_call_raw hEP hDP (by rw [hPP]; rfl) ?_
                  refine (hPush.to_pwpn fuelN).weaken ?_
                  intro cP stP hP hokP resP htrP
                  rw [hRP] at htrP; obtain ⟨fid, rfl⟩ := takeResults_one_eq htrP
                  obtain ⟨hszP, hwsP, hg10P, hg41P, hPOk⟩ := hP hokP fid htrP
                  simp only [List.cons_append, List.nil_append]
                  apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
                  · intro _; exact hFail _ rfl
                  · intro hfidNz
                    have hfidNe : fid ≠ 0 := by
                      simp only [setAt, beq_self_eq_true, ↓reduceIte, Wasm.boolToU32] at hfidNz
                      intro h; subst h; simp at hfidNz
                    obtain ⟨hfidEq, hg6P, _, hFreshP, AP, hMonoP, hInvP⟩ := hPOk hfidNe
                    have hg6D' : stD.globals 6 = UInt32.ofNat (lctxBase.toNat + (sloc 6).toNat) :=
                      hg6D.trans (hg6In.trans (hg6S.trans hg6V))
                    have hfidVal : fid = UInt32.ofNat (lctxBase.toNat + 1 + (sloc 6).toNat) := by
                      rw [hfidEq, hg6D']; apply UInt32.toNat_inj.mp
                      rw [UInt32.toNat_add, ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)]
                      have : (1 : UInt32).toNat = 1 := rfl; omega
                    have hlctxNext : { fvarId := fid, type := AD.denoteExpr rTy, val? := some (AD.denoteExpr rVal) } :: lctxK =
                        letSpineLctx lctx0 lctxBase.toNat lets ((sloc 6).toNat + 1) := by
                      simp only [letSpineLctx, List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem (show (sloc 6).toNat < lets.length by omega),
                        Option.getD_some, lctxK, hfidVal, hTyDD, hValDD]
                      rfl
                    have hPushLctx : ∀ lctx' : VLctx,
                        { fvarId := fid, type := AD.denoteExpr rTy, val? := some (AD.denoteExpr rVal) } :: lctxK = lctx' →
                        ∃ AP' : ArenaValid stP.mem stP.globals envV lctx', ArenaMono AD AP' ∧ O.inv AP' := by
                      rintro _ rfl; exact ⟨AP, hMonoP, hInvP⟩
                    obtain ⟨AP', hMonoDP', hInvP'⟩ := hPushLctx _ hlctxNext
                    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
                    apply pwpn_localGet
                    simp only [setAt, show (1 == 10) = false by decide, show (1 == 9) = false by decide,
                      show (1 == 8) = false by decide, show (1 == 7) = false by decide,
                      show (6 == 10) = false by decide, show (6 == 9) = false by decide,
                      show (6 == 8) = false by decide, show (6 == 7) = false by decide,
                      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hl1']
                    obtain ⟨spF, bF, hEF, hDF, hPF, hRF, hMkFv⟩ := O.mkFVar_pwp AP' hInvP' fid
                    refine pwpn_call_raw hEF hDF (by rw [hPF]; rfl) ?_
                    refine (hMkFv.to_pwpn fuelN).weaken ?_
                    intro cF stF hF hokF resF htrF
                    rw [hRF] at htrF; obtain ⟨fvNode, rfl⟩ := takeResults_one_eq htrF
                    obtain ⟨hszF, hwsF, hg6F, hg10F, hg41F, AF, hMonoF, hInvF, hfvV, hfvD⟩ := hF hokF fvNode htrF
                    simp only [List.cons_append, List.nil_append]
                    have ⟨hAddr1Eq, hAddr1Lo, hAddr1Hi⟩ := wsB_slot_addr (base := spBase) (idx := sloc 6) hBaseLo (by omega)
                    have ⟨hAddr2Eq, hAddr2Lo, hAddr2Hi⟩ := wsB_slot_addr (base := spVals) (idx := sloc 6) (by omega) (by omega)
                    apply pwpn_i32Store_raw; intro ea1 hea1 _
                    have hea1Eq : ea1 = spBase + (sloc 6 <<< (2 &&& 31)) := by simp [effectiveAddr] at hea1; exact hea1.2.symm
                    subst hea1Eq
                    let m1 := write32Raw stF.mem (spBase + (sloc 6 <<< (2 &&& 31))) fvNode
                    have hm1Disj : ∀ x : UInt32, (x.toNat < O.spFloor.toNat ∨ 0x3C000000 ≤ x.toNat) → m1.read8 x = stF.mem.read8 x := by
                      intro x hx; rw [hFloorEq] at hx
                      exact Wasm.Hoare.write32Raw_read8_disjoint (by omega)
                        (Or.elim hx (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
                    let AM1 := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod (m' := m1) AF rfl (fun _ _ => rfl)
                      (fun x hx => hm1Disj x (Or.elim hx (fun h => Or.inl (by rw [hFloorEq]; omega)) Or.inr))
                    have hInvM1 : O.inv AM1 := O.inv_wsB (m' := m1) AF rfl (fun _ _ => rfl) (by rw [hFloorEq, hg10F, hg10P, hg10D, hg10In, hg10S, hg10V]; omega) hm1Disj hInvF
                    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
                    apply pwpn_localGet
                    simp only [setAt, show (2 == 10) = false by decide, show (2 == 9) = false by decide,
                      show (2 == 8) = false by decide, show (2 == 7) = false by decide,
                      show (6 == 10) = false by decide, show (6 == 9) = false by decide,
                      show (6 == 8) = false by decide, show (6 == 7) = false by decide,
                      show (8 == 10) = false by decide, show (8 == 9) = false by decide,
                      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hl2']
                    apply pwpn_i32Store_raw; intro ea2 hea2 _
                    have hea2Eq : ea2 = spVals + (sloc 6 <<< (2 &&& 31)) := by simp [effectiveAddr] at hea2; exact hea2.2.symm
                    subst hea2Eq
                    let m2 := write32Raw m1 (spVals + (sloc 6 <<< (2 &&& 31))) rVal
                    have hm2Disj : ∀ x : UInt32, (x.toNat < O.spFloor.toNat ∨ 0x3C000000 ≤ x.toNat) → m2.read8 x = m1.read8 x := by
                      intro x hx; rw [hFloorEq] at hx
                      exact Wasm.Hoare.write32Raw_read8_disjoint (by omega)
                        (Or.elim hx (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
                    let AM2 := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod (m' := m2) AM1 rfl (fun _ _ => rfl)
                      (fun x hx => hm2Disj x (Or.elim hx (fun h => Or.inl (by rw [hFloorEq]; omega)) Or.inr))
                    have hInvM2 : O.inv AM2 := O.inv_wsB (m' := m2) AM1 rfl (fun _ _ => rfl) (by rw [hFloorEq, hg10F, hg10P, hg10D, hg10In, hg10S, hg10V]; omega) hm2Disj hInvM1
                    have hMono1M2 : ArenaMono A1 AM2 :=
                      ArenaMono.trans hMono1D (ArenaMono.trans hMonoDP' (ArenaMono.trans hMonoF ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩))
                    have hcurVM2 : AM2.exprValid (sloc 4) := (hMono1M2.1 _ hcurV).1
                    apply pwpn_localGet
                    simp only [setAt, show (4 == 10) = false by decide, show (4 == 9) = false by decide,
                      show (4 == 8) = false by decide, show (4 == 7) = false by decide, Bool.false_eq_true, ↓reduceIte]
                    refine pwpn_call_raw O.hEnv210 decode_spec_210 rfl ?_
                    refine (exprField_pwp AM2 hcurVM2 16 (by decide) ?_).to_pwpn fuelN
                    intro _ resD2 htrD2; simp only [spec_210, takeResults, Option.some.injEq] at htrD2; rw [← htrD2]
                    simp only [List.cons_append, List.nil_append]
                    let rNext := m2.read32 (exprAddr (sloc 4) + 16)
                    have hnsM2 := AM2.expr_node_spec (sloc 4) hcurVM2
                    rw [(hMono1M2.1 _ hcurV).2, hcurD, hDrop] at hnsM2; simp only [wrapLet] at hnsM2
                    obtain ⟨_, _, _, _, _, _, hNextV, hNextD⟩ := hnsM2
                    apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Add; apply pwpn_localSet
                    apply pwpn_br
                    have hiAddNat : (sloc 6 + 1).toNat = (sloc 6).toNat + 1 := by
                      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega
                    have hws1F : memAgreeOn smem stF.mem 0x3B000000 (g 10).toNat := by
                      have hg10D' : stD.globals 10 = g 10 := hg10D.trans (hg10In.trans (hg10S.trans hg10V))
                      have h1 : memAgreeOn stD.mem stP.mem 0x3B000000 (g 10).toNat := by rw [← hg10D']; exact hwsP
                      have h2 : memAgreeOn stP.mem stF.mem 0x3B000000 (g 10).toNat := by rw [← hg10D', ← hg10P]; exact hwsF
                      exact memAgreeOn_trans hws1D (memAgreeOn_trans h1 h2)
                    have hm2ReadOld : ∀ a : UInt32, 0x3B000000 ≤ a.toNat → a.toNat + 4 ≤ (g 10).toNat →
                        (a.toNat + 4 ≤ spBase.toNat + (sloc 6).toNat * 4 ∨ spBase.toNat + (sloc 6).toNat * 4 + 4 ≤ a.toNat) →
                        (a.toNat + 4 ≤ spVals.toNat + (sloc 6).toNat * 4 ∨ spVals.toNat + (sloc 6).toNat * 4 + 4 ≤ a.toNat) →
                        m2.read32 a = smem.read32 a := by
                      intro a ha1 ha2 hd1 hd2
                      have h1 : m2.read32 a = m1.read32 a :=
                        Wasm.Hoare.write32Raw_read32_disjoint (by omega) (by omega)
                          (Or.elim hd2 (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
                      have h2 : m1.read32 a = stF.mem.read32 a :=
                        Wasm.Hoare.write32Raw_read32_disjoint (by omega) (by omega)
                          (Or.elim hd1 (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
                      rw [h1, h2]; exact (read32_eq_of_memAgreeOn hws1F ha1 ha2 (by omega)).symm
                    have hReadFvNew : m2.read32 (spBase + (sloc 6 <<< (2 &&& 31))) = fvNode := by
                      have h1 : m2.read32 (spBase + (sloc 6 <<< (2 &&& 31))) = m1.read32 (spBase + (sloc 6 <<< (2 &&& 31))) :=
                        Wasm.Hoare.write32Raw_read32_disjoint (by omega) (by omega) (Or.inl (by omega))
                      rw [h1]; exact Wasm.Hoare.write32Raw_read32_same (by omega)
                    have hReadValNew : m2.read32 (spVals + (sloc 6 <<< (2 &&& 31))) = rVal :=
                      Wasm.Hoare.write32Raw_read32_same (by omega)
                    have hArgsNext : ArgsValid AM2 spBase ((sloc 6).toNat + 1)
                        ((List.range ((sloc 6).toNat + 1)).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) := by
                      refine ⟨by simp, by omega, by unfold Kernel.memSizeBytes; omega, fun j hj => ?_⟩
                      have hjLt : j < (sloc 6).toNat + 1 := by simpa using hj
                      simp only [List.getElem_map, List.getElem_range]
                      by_cases hjeq : j = (sloc 6).toNat
                      · subst hjeq
                        have hEqAddr : spBase + UInt32.ofNat ((sloc 6).toNat * 4) = spBase + (sloc 6 <<< (2 &&& 31)) := by
                          apply UInt32.toNat_inj.mp; rw [UInt32.toNat_add, ofNat_toNat_lt (by omega), hAddr1Eq]; omega
                        rw [hEqAddr, hReadFvNew]; exact ⟨hfvV, hfvD.trans (by rw [hfidVal])⟩
                      · have hAddrJ : (spBase + UInt32.ofNat (j * 4)).toNat = spBase.toNat + j * 4 := by
                          rw [UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
                        rw [hm2ReadOld _ (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))]
                        have ⟨hv, hd⟩ := hArgs.2.2.2 j (by simp; omega)
                        simp only [List.getElem_map, List.getElem_range] at hd
                        exact ⟨(hMono1M2.1 _ hv).1, (hMono1M2.1 _ hv).2.trans hd⟩
                    have hSlotsNext : ∀ (j : Nat) (hj : j < (sloc 6).toNat + 1) (hjN : j < n.toNat),
                        let fvE := m2.read32 (spBase + (UInt32.ofNat j <<< (2 &&& 31)))
                        let valE := m2.read32 (spVals + (UInt32.ofNat j <<< (2 &&& 31)))
                        let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
                        AM2.exprValid fvE ∧ AM2.denoteExpr fvE = .fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)) ∧
                        AM2.exprValid valE ∧ AM2.denoteExpr valE = VExpr.instantiateRevClosed fvs 0 (lets[j]'(by omega)).2.2 ∧
                        (AM2.denoteExpr valE).looseBVarRange = 0 := by
                      intro j hj hjN
                      by_cases hjeq : j = (sloc 6).toNat
                      · subst hjeq; rw [UInt32.ofNat_toNat, hReadFvNew, hReadValNew]
                        have hValVM2 : AM2.exprValid rVal := (hMonoF.1 _ (hMonoDP'.1 _ hValVD).1).1
                        have hValDM2 : AM2.denoteExpr rVal = VExpr.instantiateRevClosed fvsK 0 (lets[(sloc 6).toNat]'(by omega)).2.2 :=
                          (hMonoF.1 _ (hMonoDP'.1 _ hValVD).1).2.trans ((hMonoDP'.1 _ hValVD).2.trans hValDD)
                        exact ⟨hfvV, hfvD.trans (by rw [hfidVal]), hValVM2, hValDM2, by rw [hValDM2, ← hValD]; exact hValCl⟩
                      · have ⟨_, h1lo, h1hi⟩ := wsB_slot_addr (base := spBase) (idx := UInt32.ofNat j) hBaseLo (by rw [ofNat_toNat_lt (by omega)]; omega)
                        have ⟨_, h2lo, h2hi⟩ := wsB_slot_addr (base := spVals) (idx := UInt32.ofNat j) (by omega) (by rw [ofNat_toNat_lt (by omega)]; omega)
                        have h1eq : (spBase + (UInt32.ofNat j <<< (2 &&& 31))).toNat = spBase.toNat + j * 4 := by
                          have := (wsB_slot_addr (base := spBase) (idx := UInt32.ofNat j) hBaseLo (by rw [ofNat_toNat_lt (by omega)]; omega)).1
                          rw [ofNat_toNat_lt (by omega)] at this; exact this
                        have h2eq : (spVals + (UInt32.ofNat j <<< (2 &&& 31))).toNat = spVals.toNat + j * 4 := by
                          have := (wsB_slot_addr (base := spVals) (idx := UInt32.ofNat j) (by omega) (by rw [ofNat_toNat_lt (by omega)]; omega)).1
                          rw [ofNat_toNat_lt (by omega)] at this; exact this
                        rw [hm2ReadOld _ h1lo (by omega) (Or.inl (by omega)) (Or.inl (by omega)),
                            hm2ReadOld _ h2lo (by omega) (Or.inr (by omega)) (Or.inl (by omega))]
                        obtain ⟨h1v, h1d, h2v, h2d, h2cl⟩ := hSlots j (by omega) hjN
                        exact ⟨(hMono1M2.1 _ h1v).1, (hMono1M2.1 _ h1v).2.trans h1d,
                          (hMono1M2.1 _ h2v).1, (hMono1M2.1 _ h2v).2.trans h2d, by rw [(hMono1M2.1 _ h2v).2]; exact h2cl⟩
                    have hStepsNext : ∀ (j : Nat) (hj : j < (sloc 6).toNat + 1) (hjL : j < lets.length),
                        let fid' := UInt32.ofNat (lctxBase.toNat + 1 + j)
                        let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
                        let tyI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hjL).2.1
                        let valI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hjL).2.2
                        VLctx.find? (letSpineLctx lctx0 lctxBase.toNat lets j) fid' = none ∧
                        (∃ u : VLevel, HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) tyI (.sort u)) ∧
                        HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) valI tyI := by
                      intro j hj hjL
                      by_cases hjeq : j = (sloc 6).toNat
                      · subst hjeq; exact ⟨by rw [← hfidVal]; exact hFreshP, ⟨AS.denoteLevel uId, hTySort'⟩, hValHasTy'⟩
                      · exact hSteps j (by omega) hjL
                    have hNextSz : sizeOf (wrapLet (lets.drop ((sloc 6).toNat + 1)) bodyExpr) ≤ sizeOf (A.denoteExpr root) := by
                      have hlt : sizeOf (wrapLet (lets.drop ((sloc 6).toNat + 1)) bodyExpr) < sizeOf (A1.denoteExpr (sloc 4)) := by
                        rw [hcurD, hDrop]; rcases lets[(sloc 6).toNat]'(by omega) with ⟨_, _, _⟩; simp [wrapLet]; omega
                      omega
                    have hLoc6Inner : (setAt (setAt (setAt (setAt (setAt sloc 7 rTy) 8 rVal) 9 t2) 10 fid) 4 rNext) 6 = sloc 6 := by
                      simp [setAt]
                    have hLoc6Set : (setAt (setAt (setAt (setAt (setAt (setAt sloc 7 rTy) 8 rVal) 9 t2) 10 fid) 4 rNext) 6
                        ((setAt (setAt (setAt (setAt (setAt sloc 7 rTy) 8 rVal) 9 t2) 10 fid) 4 rNext) 6 + 1)) 6 = sloc 6 + 1 := by
                      simp [setAt]
                    have hLoc4Set : (setAt (setAt (setAt (setAt (setAt (setAt sloc 7 rTy) 8 rVal) 9 t2) 10 fid) 4 rNext) 6
                        ((setAt (setAt (setAt (setAt (setAt sloc 7 rTy) 8 rVal) 9 t2) 10 fid) 4 rNext) 6 + 1)) 4 = rNext := by
                      simp [setAt]
                    refine ⟨rfl, hg10F.trans (hg10P.trans (hg10D.trans (hg10In.trans (hg10S.trans hg10V)))),
                      hg41F.trans (hg41P.trans (hg41D.trans (hg41In.trans (hg41S.trans hg41V)))),
                      fun k hk4 hk6 hk7 hk8 hk9 hk10 => by
                        simp [setAt, hk4, hk6, hk7, hk8, hk9, hk10, hlocK k hk4 hk6 hk7 hk8 hk9 hk10],
                      by dsimp only; rw [hLoc6Set, hiAddNat]; omega,
                      by dsimp only; rw [hLoc6Set, hiAddNat, hg6F, hg6P, hfidVal]; congr 1; omega, ?_⟩
                    have hEqLctx : letSpineLctx lctx0 lctxBase.toNat lets
                        ((setAt (setAt (setAt (setAt (setAt (setAt sloc 7 rTy) 8 rVal) 9 t2) 10 fid) 4 rNext) 6
                          ((setAt (setAt (setAt (setAt (setAt sloc 7 rTy) 8 rVal) 9 t2) 10 fid) 4 rNext) 6 + 1)) 6).toNat =
                        letSpineLctx lctx0 lctxBase.toNat lets ((sloc 6).toNat + 1) := by
                      rw [hLoc6Set, hiAddNat]
                    dsimp only; rw [hEqLctx]
                    refine ⟨AM2, ArenaMono.trans hExt1 hMono1M2, hInvM2,
                      by rw [hLoc4Set]; exact hNextV,
                      by rw [hLoc4Set, hNextD]; exact hNextSz,
                      by rw [hLoc4Set, hLoc6Set, hiAddNat]; exact hNextD,
                      by rw [hLoc6Set, hiAddNat]; exact hArgsNext,
                      by rw [hLoc6Set, hiAddNat]; exact hSlotsNext,
                      by rw [hLoc6Set, hiAddNat]; exact hStepsNext⟩
          · intro hg41Nz
            have hg410 : stVal.globals 41 = 0 := hg41Val.trans (hg41Ty.trans hg41)
            simp [hg410, Wasm.boolToU32] at hg41Nz

/-- **Flagship Fuel-Indexed Real-Bytecode Theorem for `$chk_infer_let` (`spec_243`)**:
    Proves `Wasm.Hoare.PWPn env (fuelN + 1)` directly on `body_chk_infer_let.instrs`
    with recursive callees bound at fuel `fuelN` and realistic below-SP framing! -/
theorem chk_infer_let_pwpn {env : ModuleEnv} {envV : VEnv} {lctx : VLctx} {fuelN : Nat}
    (O : LetOpsN env envV fuelN) {m g} (A : ArenaValid m g envV lctx) (hInv : O.inv A)
    (e : UInt32) (heV : A.exprValid e) (heCl : (A.denoteExpr e).looseBVarRange = 0)
    (hSz : sizeOf (A.denoteExpr e) < 2 ^ 28)
    (hSpLo : 0x3B000000 ≤ (g 10).toNat) (hSpHi : (g 10).toNat ≤ 0x3BFFFFF0)
    (hFloorEq : O.spFloor = g 10)
    (hLctxRoom : (g 6).toNat + sizeOf (A.denoteExpr e) < 2 ^ 32)
    (hg41 : g 41 = 0)
    (hFreshFVar : ∀ id : VName, (g 6).toNat < id.toNat → (A.denoteExpr e).occursFVar id = false) :
    PWPn env (fuelN + 1) body_chk_infer_let.instrs ⟨initLocals [e], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) →
        ∀ ty, takeResults 1 st'.stack = some [ty] → ty ≠ 0 →
          st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = 0 ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            ArenaMono A A' ∧ O.inv A' ∧ A'.exprValid ty ∧
            HasType envV lctx (A.denoteExpr e) (A'.denoteExpr ty)) := by
  unfold body_chk_infer_let; dsimp only
  apply pwpn_globalGet; apply pwpn_localSet
  apply pwpn_globalGet; apply pwpn_localSet
  obtain ⟨spG, bG, hEG, hDG, hPG, hRG, hGet⟩ := O.r2CtxGet_pwp m g
  refine pwpn_call_raw O.hEnv118 decode_spec_118 rfl ?_
  unfold r2LctxSaveInstrs
  refine pwpn_call_same_raw hEG hDG (by rw [hPG]; rfl) ?_
  refine (hGet.to_pwpn fuelN).weaken ?_
  intro cG stG hG hokG resG htrG
  rw [hRG] at htrG; obtain ⟨savedCtx, rfl⟩ := takeResults_one_eq htrG
  obtain ⟨hmG, hgG⟩ := hG hokG savedCtx htrG; rw [hmG, hgG]
  simp only [List.cons_append, List.nil_append]
  apply pwpn_nil; intro _ resS htrS
  simp only [spec_118, takeResults, Option.some.injEq] at htrS; rw [← htrS]
  simp only [List.cons_append, List.nil_append]
  apply pwpn_localSet; apply pwpn_localGet; apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_localSet
  -- Count loop (pure non-recursive, lifted via `pwpn_seq`)
  let loc0 := setAt (setAt (setAt (setAt (setAt (initLocals [e]) 1 (g 10)) 3 (g 6)) 13 savedCtx) 4 e) 5 0
  let countLoopInstr : Instr :=
    .block .empty
      [.loop .empty
        [.localGet 4, .call FuncId.chk_expr_tag, .i32Const 7, .i32Ne, .brIf 1,
         .localGet 5, .i32Const 1, .i32Add, .localSet 5,
         .localGet 4, .call FuncId.chk_expr_d, .localSet 4, .br 0]]
  refine pwpn_seq (is1 := [countLoopInstr]) ?_
  have hCnt : Proofs.InferAppBinder.PWP env [countLoopInstr] ⟨loc0, g, m, []⟩
      (fun c st1 => c = .normal ∧ st1.globals = g ∧ st1.mem = m ∧ st1.stack = [] ∧
        ∃ lets bodyExpr,
          (∀ k, k ≠ 4 → k ≠ 5 → st1.locals k = loc0 k) ∧
          lets.length = (st1.locals 5).toNat ∧ (st1.locals 5).toNat ≤ sizeOf (A.denoteExpr e) ∧
          A.denoteExpr e = wrapLet lets bodyExpr) := by
    let CInv : StatePred := fun s =>
      s.stack = [] ∧ s.globals = g ∧ s.mem = m ∧
      (∀ k, k ≠ 4 → k ≠ 5 → s.locals k = loc0 k) ∧
      A.exprValid (s.locals 4) ∧
      (s.locals 5).toNat + sizeOf (A.denoteExpr (s.locals 4)) ≤ sizeOf (A.denoteExpr e) ∧
      ∃ lets, lets.length = (s.locals 5).toNat ∧
        A.denoteExpr e = wrapLet lets (A.denoteExpr (s.locals 4))
    apply Proofs.InferAppBinder.pwp_block
    refine Proofs.InferAppBinder.pwp_loop CInv ?_ ?_
    · refine ⟨rfl, rfl, rfl, fun _ _ _ => rfl, by simp [loc0, setAt]; exact heV,
        by simp [loc0, setAt], [], by simp [loc0, setAt], by simp [loc0, setAt, wrapLet]⟩
    · intro s ⟨hstk, hgE, hmE, hlocK, hcurV, hSzI, lets, hLen, hWrap⟩
      rcases s with ⟨sl, sg, sm, ss⟩; dsimp only at hstk hgE hmE hlocK hcurV hSzI hLen hWrap
      cases hstk; cases hgE; cases hmE
      apply Proofs.InferAppBinder.pwp_localGet
      refine Proofs.InferAppBinder.pwp_call O.hEnv206 decode_spec_206 rfl ?_
      refine exprField_pwp A hcurV 0 (by decide) ?_
      intro _ resT htrT; simp only [spec_206, takeResults, Option.some.injEq] at htrT; rw [← htrT]
      simp only [List.cons_append, List.nil_append, UInt32.add_zero]
      apply Proofs.InferAppBinder.pwp_i32Const; apply Proofs.InferAppBinder.pwp_i32Ne
      apply Proofs.InferAppBinder.pwp_brIf
      · intro _; exact Proofs.InferAppBinder.pwp_nil ⟨rfl, rfl, rfl, rfl, lets, A.denoteExpr (sl 4), hlocK, hLen, by dsimp only; omega, hWrap⟩
      · intro hIs7
        have hTag7 : m.read32 (exprAddr (sl 4)) = 7 := by
          simp only [Wasm.boolToU32] at hIs7
          by_cases h : m.read32 (exprAddr (sl 4)) = 7
          · exact h
          · simp [h] at hIs7
        have hns := A.expr_node_spec (sl 4) hcurV
        cases hden : A.denoteExpr (sl 4) with
        | letE nm ty val bd =>
          rw [hden] at hns hSzI hWrap; obtain ⟨_, _, _, _, _, _, hdV, hdD⟩ := hns
          apply Proofs.InferAppBinder.pwp_localGet; apply Proofs.InferAppBinder.pwp_i32Const
          apply Proofs.InferAppBinder.pwp_i32Add; apply Proofs.InferAppBinder.pwp_localSet
          apply Proofs.InferAppBinder.pwp_localGet
          simp only [setAt, show (4 == 5) = false by decide, Bool.false_eq_true, ↓reduceIte]
          refine Proofs.InferAppBinder.pwp_call O.hEnv210 decode_spec_210 rfl ?_
          refine exprField_pwp A hcurV 16 (by decide) ?_
          intro _ resD htrD; simp only [spec_210, takeResults, Option.some.injEq] at htrD; rw [← htrD]
          simp only [List.cons_append, List.nil_append]
          apply Proofs.InferAppBinder.pwp_localSet; apply Proofs.InferAppBinder.pwp_br
          have hAdd1 : (sl 5 + 1).toNat = (sl 5).toNat + 1 := by
            rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega
          have hSzBd : sizeOf bd < sizeOf (VExpr.letE nm ty val bd) := by simp; omega
          refine ⟨rfl, rfl, rfl, fun k hk4 hk5 => by simp [setAt, hk4, hk5, hlocK k hk4 hk5],
            by simp [setAt]; exact hdV, by simp [setAt, hAdd1, hdD]; omega,
            lets ++ [(nm, ty, val)], by simp [setAt, hAdd1, hLen],
            by simp only [setAt, beq_self_eq_true, ↓reduceIte, hdD, wrapLet_snoc]; exact hWrap⟩
        | bvar _ | fvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ =>
          rw [hden] at hns; simp [hTag7] at hns
  refine (hCnt.to_pwpn (fuelN + 1)).weaken ?_
  intro c1 st1 ⟨hc1, hg1, hm1, hstk1, lets, bodyExpr, hlocC, hLenC, hNC, hWrap⟩
  subst hc1; rcases st1 with ⟨locC, g1, m1, stk1⟩
  dsimp only at hg1 hm1 hstk1 hlocC hLenC hNC hWrap; cases hg1; cases hm1; cases hstk1
  have hl1C : locC 1 = g 10 := by rw [hlocC 1 (by decide) (by decide)]; simp [loc0, setAt]
  have hl3C : locC 3 = g 6 := by rw [hlocC 3 (by decide) (by decide)]; simp [loc0, setAt]
  have hl0C : locC 0 = e := by rw [hlocC 0 (by decide) (by decide)]; simp [loc0, setAt, Wasm.VCG.initLocals_zero]
  have hl13C : locC 13 = savedCtx := by rw [hlocC 13 (by decide) (by decide)]; simp [loc0, setAt]
  let spVals := g 10 + (locC 5 <<< (2 &&& 31))
  apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
  rw [hl1C]
  apply pwpn_localSet; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl
  apply pwpn_i32Add; apply pwpn_i32Const; apply pwpn_i32GtU
  apply pwpn_ifElse
  · intro _
    obtain ⟨spE, bE, hEE, hDE, hPE, hRE, hErr⟩ := O.setError_pwp m g 13 e (locC 5)
    apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_localGet
    refine pwpn_call_raw hEE hDE (by rw [hPE]; rfl) ?_
    simp only [setAt, show (0 == 2) = false by decide, show (5 == 2) = false by decide,
      Bool.false_eq_true, ↓reduceIte, hl0C, List.nil_append, List.cons_append]
    refine (hErr.to_pwpn fuelN).weaken ?_
    intro _ stE hE hokE resE htrE
    rw [hRE] at htrE; obtain ⟨hstkE, _⟩ := hE hokE
    rw [hstkE] at htrE; simp [takeResults] at htrE; subst htrE
    apply pwpn_i32Const; apply pwpn_ret
    intro _ ty htr hne; simp [takeResults] at htr; exact absurd htr.symm hne
  · intro hNoOvf
    have hValsLe : (spVals + (locC 5 <<< (2 &&& 31))).toNat ≤ 0x3BFFFFF0 := by
      simp only [setAt, beq_self_eq_true, show (5 == 2) = false by decide, Bool.false_eq_true,
        ↓reduceIte, Wasm.boolToU32] at hNoOvf
      have hnot : ¬ (spVals + (locC 5 <<< (2 &&& 31)) > (0x3BFFFFF0 : UInt32)) := by
        intro hlt
        change ((if decide (spVals + (locC 5 <<< (2 &&& 31)) > (0x3BFFFFF0 : UInt32)) = true then (1 : UInt32) else 0) != 0) = false at hNoOvf
        rw [decide_eq_true hlt] at hNoOvf; exact absurd hNoOvf (by decide)
      have hC : (0x3BFFFFF0 : UInt32).toNat = 0x3BFFFFF0 := by decide
      have hnot' : ¬ (0x3BFFFFF0 : UInt32).toNat < (spVals + (locC 5 <<< (2 &&& 31))).toNat :=
        fun h => hnot (UInt32.lt_iff_toNat_lt.mpr h)
      omega
    have hShN : (locC 5 <<< (2 &&& 31)).toNat = (locC 5).toNat * 4 := by
      rw [UInt32.toNat_shiftLeft]; have : ((2 : UInt32) &&& 31).toNat % 32 = 2 := by decide
      rw [this, Nat.shiftLeft_eq]; omega
    have hValsEq : spVals.toNat = (g 10).toNat + (locC 5).toNat * 4 := by
      show (g 10 + (locC 5 <<< (2 &&& 31))).toNat = (g 10).toNat + (locC 5).toNat * 4
      rw [UInt32.toNat_add, hShN]; omega
    have hValsHi : spVals.toNat + (locC 5).toNat * 4 ≤ 0x3BFFFFF0 := by
      have : (spVals + (locC 5 <<< (2 &&& 31))).toNat = spVals.toNat + (locC 5).toNat * 4 := by
        rw [UInt32.toNat_add, hShN]; omega
      omega
    apply pwpn_nil
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
    apply pwpn_globalSet
    let gB := setAt g 10 (spVals + (locC 5 <<< (2 &&& 31)))
    have hgB : ∀ k, k ≠ 10 → gB k = g k := fun k hk => by simp [gB, setAt, hk]
    have hgB10 : (gB 10).toNat = spVals.toNat + (locC 5).toNat * 4 := by
      simp only [gB, setAt, beq_self_eq_true, ↓reduceIte]; rw [UInt32.toNat_add, hShN]; omega
    let AB := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod A rfl hgB (fun _ _ => rfl)
    have hInvB : O.inv AB := O.inv_wsB A rfl hgB (by rw [hFloorEq, hgB10]; omega) (fun _ _ => rfl) hInv
    have hFailCleanup : ∀ (s : ByteState), s.stack = [] →
        PWPn env (fuelN + 1) [.localGet 3, .localGet 13, .localGet 1, .call FuncId.chk_lctx_cleanup, .i32Const 0] s
          (fun c st' => (c = .normal ∨ c = .ret) →
            ∀ ty, takeResults 1 st'.stack = some [ty] → ty ≠ 0 →
              st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = 0 ∧
              ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
                ArenaMono A A' ∧ O.inv A' ∧ A'.exprValid ty ∧
                HasType envV lctx (A.denoteExpr e) (A'.denoteExpr ty)) := by
      intro s hstk; rcases s with ⟨sl, sg, sm, ss⟩; subst hstk
      apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet
      refine pwpn_call_raw O.hEnv239 decode_spec_239 rfl (fun _ _ _ _ _ => ?_)
      intro _ resCl htrCl
      have hEmpCl : resCl = [] := by change takeResults 0 _ = some resCl at htrCl; simp [takeResults] at htrCl; exact htrCl
      subst hEmpCl; simp only [List.nil_append]
      apply pwpn_i32Const; apply pwpn_nil
      intro _ ty htr hne; simp [takeResults] at htr; exact absurd htr.symm hne
    apply pwpn_block
    apply pwpn_localGet; apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_localSet
    refine let_down_loop_pwpn O AB hInvB _ e (g 10) spVals (g 6) (locC 5) lets bodyExpr
      (by simp [setAt, hl1C]) (by simp [setAt]; rfl) (by simp [setAt, hl0C])
      (by simp [setAt]) (by simp [setAt]) (by simp [gB, setAt]) (by simp [gB, setAt, hg41])
      hFloorEq hLenC hSpLo hValsEq hValsHi hgB10 (by omega) heV heCl
      (by change sizeOf (A.denoteExpr e) < 2 ^ 32; omega) hWrap
      (fun id hid => by rw [← hWrap]; exact hFreshFVar id hid) hFailCleanup ?_
    intro mD gD AD locD hMonoD hInvD hg6D hg10D hg41D hlocD hBdV hBdD hBdSz hArgsD hSlotsD hStepsD
    have hl1D : locD 1 = g 10 := by rw [hlocD 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [setAt, hl1C]
    have hl2D : locD 2 = spVals := by rw [hlocD 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [setAt]; rfl
    have hl3D : locD 3 = g 6 := by rw [hlocD 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [setAt, hl3C]
    have hl5D : locD 5 = locC 5 := by rw [hlocD 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [setAt]
    have hl13D : locD 13 = savedCtx := by rw [hlocD 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [setAt, hl13C]
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet
    let lctxN := letSpineLctx lctx (g 6).toNat lets (locC 5).toNat
    let fvsN := (List.range (locC 5).toNat).map (fun j => VExpr.fvar (UInt32.ofNat ((g 6).toNat + 1 + j)))
    let CBd := O.substCtor lctxN mD gD (g 10) (locC 5).toNat
    refine pwpn_call_raw O.hEnv236 decode_spec_236 rfl ?_
    rw [hl1D, hl5D]; simp only [List.nil_append, List.cons_append]
    refine ((Proofs.InferAppBinder.PWP.of_wp (chk_inst_if_loose_triple env envV lctxN (g 10) (locC 5) fvsN CBd
      O.hEnv80 O.hEnv130 O.hEnv131 O.hEnv132 O.hEnv211 (Or.inr (by omega)) AD (locD 4)
      (by rw [hBdD]; change sizeOf bodyExpr < 2 ^ 32; change sizeOf bodyExpr ≤ sizeOf (A.denoteExpr e) at hBdSz; omega)
      (O.substCtor_init AD (g 10) (locC 5).toNat hInvD) hArgsD
      (O.freshEpoch AD hInvD) hBdV _ rfl)).to_pwpn fuelN).weaken ?_
    intro cIB stIB ⟨_, rBd, hstkIB, AIB, hCIB, hExtIB, _, hBdVIB, hBdDIB⟩ hokIB resIB htrIB
    rw [hstkIB] at htrIB; simp only [spec_236, takeResults, Option.some.injEq] at htrIB; rw [← htrIB]
    obtain ⟨hInvIB, hwsIB, hg6IB, hg10IB, hg41IB⟩ := O.substCtor_out AIB (g 10) (locC 5).toNat hCIB
    have hMonoIB := ArenaMono.of_arenaExt hExtIB; rw [hBdD] at hBdDIB
    apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
    · intro _; exact hFailCleanup _ rfl
    · intro _
      have hg10IB' : (stIB.globals 10).toNat = spVals.toNat + (locC 5).toNat * 4 := by
        rw [hg10IB, hg10D]; exact hgB10
      have hg6IB' : stIB.globals 6 = UInt32.ofNat ((g 6).toNat + (locC 5).toNat) := hg6IB.trans hg6D
      have hBdCl : (AIB.denoteExpr rBd).looseBVarRange = 0 := by
        rw [hBdDIB]
        have hfvsCl : ∀ x ∈ fvsN, x.looseBVarRange = 0 := by
          intro x hx; simp only [fvsN, List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
        have h1 := lbr_instantiateRevClosed_le fvsN hfvsCl bodyExpr 0
        have h2 : bodyExpr.looseBVarRange ≤ (locC 5).toNat := hLenC ▸ (lbr_wrapLet_sub (by rw [← hWrap]; exact heCl)).2
        simp only [fvsN, List.length_map, List.length_range] at h1
        rw [Nat.sub_eq_zero_of_le h2] at h1; exact Nat.eq_zero_of_le_zero h1
      have hBdFresh : ∀ id : VName, (stIB.globals 6).toNat < id.toNat →
          (AIB.denoteExpr rBd).occursFVar id = false := by
        intro id hid; rw [hBdDIB]
        have hid0 : (g 6).toNat < id.toNat := by rw [hg6IB', ofNat_toNat_lt (by omega)] at hid; omega
        have hfvsF : ∀ x ∈ fvsN, x.occursFVar id = false := by
          intro x hx; simp only [fvsN, List.mem_map, List.mem_range] at hx
          rcases hx with ⟨j, hj, rfl⟩; simp only [VExpr.occursFVar, beq_eq_false_iff_ne]
          intro heq; have h1 := congrArg UInt32.toNat heq
          rw [hg6IB', ofNat_toNat_lt (by omega)] at hid; rw [ofNat_toNat_lt (by omega)] at h1; omega
        exact occursFVar_instantiateRevClosed_fvars id fvsN hfvsF bodyExpr 0
          (occursFVar_wrapLet_sub (by rw [← hWrap]; exact hFreshFVar id hid0)).2
      apply pwpn_localGet
      obtain ⟨spInf, bInf, hEInf, hDInf, hPInf, hRInf, hInfB⟩ := O.infer_pwpn AIB hInvIB rBd hBdVIB
        hBdCl (by omega) (by omega) (hg41IB.trans hg41D) hBdFresh
      refine pwpn_call_raw hEInf hDInf (by rw [hPInf]; rfl) ?_
      simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
      refine hInfB.weaken ?_
      intro cInf stInf hInf hokInf resInf htrInf
      rw [hRInf] at htrInf; obtain ⟨bodyTy, rfl⟩ := takeResults_one_eq htrInf
      have hInfOk := hInf hokInf bodyTy htrInf
      simp only [List.cons_append, List.nil_append]
      apply pwpn_localSet; apply pwpn_localGet; apply pwpn_globalSet; apply pwpn_localGet
      by_cases hty0 : bodyTy = 0
      · subst hty0
        refine pwpn_call_raw O.hEnv120 decode_spec_120 rfl (fun _ _ _ _ _ => ?_)
        intro _ resR htrR
        have hEmpR : resR = [] := by change takeResults 0 _ = some resR at htrR; simp [takeResults] at htrR; exact htrR
        subst hEmpR; simp only [List.nil_append]
        apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
        · intro _; exact hFailCleanup _ rfl
        · intro hF; simp [setAt, Wasm.boolToU32] at hF
      obtain ⟨hwsInf, hg6Inf, hg10Inf, hg41Inf, AInf, hMonoInf, hInvInf, hBodyTyV, hBodyTyCl, hBodyHasTy⟩ := hInfOk hty0
      refine pwpn_call_raw O.hEnv120 decode_spec_120 rfl ?_
      simp only [setAt, show (3 == 11) = false by decide, show (3 == 4) = false by decide,
        show (13 == 11) = false by decide, show (13 == 4) = false by decide,
        Bool.false_eq_true, ↓reduceIte, hl3D, hl13D, List.nil_append]
      refine ((Proofs.InferAppBinder.PWP.of_wp (r2_lctx_restore_triple env (setAt stInf.globals 6 (g 6)) stInf.mem AInf.mem_size savedCtx _ rfl)).to_pwpn fuelN).weaken ?_
      intro _ stR ⟨_, hstkR, hgR, hszR, hmemR⟩ _ resR htrR
      rw [hstkR] at htrR; simp only [spec_120, takeResults, Option.some.injEq] at htrR; rw [← htrR]
      apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
      · intro _; exact hFailCleanup _ rfl
      · intro hResNe
        have hResNe0 : bodyTy ≠ 0 := hty0
        rw [hBdDIB] at hBodyHasTy
        have hgR6 : stR.globals 6 = g 6 := by rw [hgR]; simp [setAt]
        have hgR10 : stR.globals 10 = gD 10 := by rw [hgR]; simp [setAt, hg10Inf, hg10IB]
        have hgR41 : stR.globals 41 = 0 := by rw [hgR]; simp [setAt, hg41Inf, hg41IB, hg41D]
        have hwsDR : memAgreeOn mD stR.mem 0x3B000000 (gD 10).toNat := by
          have h1 : memAgreeOn stIB.mem stInf.mem 0x3B000000 (gD 10).toNat := by rw [← hg10IB]; exact hwsInf
          have h2 : memAgreeOn stInf.mem stR.mem 0x3B000000 (gD 10).toNat := fun x hx _ => (hmemR x (Or.inr (by omega))).symm
          exact memAgreeOn_trans hwsIB (memAgreeOn_trans h1 h2)
        have hFindAgree : ∀ id : UInt32, id ≠ 0 → id ≤ g 6 → VLctx.find? lctx id = VLctx.find? lctxN id := by
          intro id _ hle; exact (letSpineLctx_find_old lctx (g 6).toNat lets (locC 5).toNat (by omega) id hle).symm
        obtain ⟨AR0, hAR0eV, hAR0eD, hAR0lV, hAR0lD, hInvR0⟩ :=
          O.lctxRestore_arena AInf stR.mem (g 6) hInvInf hszR hmemR hFindAgree A.lctx_sp_bound
        have hAR : ∃ AR : ArenaValid stR.mem stR.globals envV lctx,
            AR.exprValid = AInf.exprValid ∧ AR.denoteExpr = AInf.denoteExpr ∧
            AR.lvlValid = AInf.lvlValid ∧ AR.denoteLevel = AInf.denoteLevel ∧ O.inv AR := by
          rw [hgR]; exact ⟨AR0, hAR0eV, hAR0eD, hAR0lV, hAR0lD, hInvR0⟩
        obtain ⟨AR, hAReV, hAReD, hARlV, hARlD, hInvR⟩ := hAR
        have hMonoInfR : ArenaMono AInf AR :=
          ⟨fun _ h => ⟨by rw [hAReV]; exact h, by rw [hAReD]⟩, fun _ h => ⟨by rw [hARlV]; exact h, by rw [hARlD]⟩⟩
        have hMonoDR : ArenaMono AD AR := ArenaMono.trans hMonoIB (ArenaMono.trans hMonoInf hMonoInfR)
        have hMono0R : ArenaMono A AR := ArenaMono.trans ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩ (ArenaMono.trans hMonoD hMonoDR)
        have hgD10Nat : (gD 10).toNat = spVals.toNat + (locC 5).toNat * 4 := by rw [hg10D]; exact hgB10
        have hSlotsR : ∀ (j : Nat) (hj : j < (locC 5).toNat),
            let fvE := stR.mem.read32 (g 10 + (UInt32.ofNat j <<< (2 &&& 31)))
            let valE := stR.mem.read32 (spVals + (UInt32.ofNat j <<< (2 &&& 31)))
            let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat ((g 6).toNat + 1 + l)))
            AR.exprValid fvE ∧ AR.denoteExpr fvE = .fvar (UInt32.ofNat ((g 6).toNat + 1 + j)) ∧
            AR.exprValid valE ∧ AR.denoteExpr valE = VExpr.instantiateRevClosed fvs 0 (lets[j]'(by omega)).2.2 ∧
            (AR.denoteExpr valE).looseBVarRange = 0 := by
          intro j hj
          have ⟨h1eq, h1lo, _⟩ := wsB_slot_addr (base := g 10) (idx := UInt32.ofNat j) hSpLo (by rw [ofNat_toNat_lt (by omega)]; omega)
          have ⟨h2eq, h2lo, _⟩ := wsB_slot_addr (base := spVals) (idx := UInt32.ofNat j) (by omega) (by rw [ofNat_toNat_lt (by omega)]; omega)
          rw [ofNat_toNat_lt (by omega)] at h1eq h2eq
          rw [(read32_eq_of_memAgreeOn hwsDR h1lo (by omega) (by omega)).symm,
              (read32_eq_of_memAgreeOn hwsDR h2lo (by omega) (by omega)).symm]
          obtain ⟨hfvV, hfvD, hvvV, hvvD, hvvCl⟩ := hSlotsD j hj
          exact ⟨(hMonoDR.1 _ hfvV).1, (hMonoDR.1 _ hfvV).2.trans hfvD,
            (hMonoDR.1 _ hvvV).1, (hMonoDR.1 _ hvvV).2.trans hvvD, by rw [(hMonoDR.1 _ hvvV).2]; exact hvvCl⟩
        -- Up loop (`$up`) in `PWPn`
        apply pwpn_localGet; apply pwpn_localSet
        let locU0 := setAt (setAt (setAt locD 4 rBd) 11 bodyTy) 6 (locC 5)
        let UInv : StatePred := fun s =>
          s.stack = [] ∧ s.globals 6 = g 6 ∧ s.globals 10 = gD 10 ∧ s.globals 41 = 0 ∧
          memAgreeOn stR.mem s.mem 0x3B000000 (gD 10).toNat ∧
          (∀ k, k ≠ 6 → k ≠ 8 → k ≠ 11 → k ≠ 12 → s.locals k = locU0 k) ∧
          (s.locals 6).toNat ≤ (locC 5).toNat ∧
          ∃ A1 : ArenaValid s.mem s.globals envV lctx,
            ArenaMono AR A1 ∧ O.inv A1 ∧ A1.exprValid (s.locals 11) ∧
            (A1.denoteExpr (s.locals 11)).looseBVarRange = 0 ∧
            let fvsK := (List.range (s.locals 6).toNat).map (fun j => VExpr.fvar (UInt32.ofNat ((g 6).toNat + 1 + j)))
            HasType envV (letSpineLctx lctx (g 6).toNat lets (s.locals 6).toNat)
              (VExpr.instantiateRevClosed fvsK 0 (wrapLet (lets.drop (s.locals 6).toNat) bodyExpr))
              (A1.denoteExpr (s.locals 11))
        have hUpDone : ∀ {mU gU} (AU : ArenaValid mU gU envV lctx) (locU : Nat → UInt32) {Qup : CtrlPred},
            (∀ st', ((Control.ret = .normal ∨ Control.ret = .ret) →
              ∀ ty, takeResults 1 st'.stack = some [ty] → ty ≠ 0 →
                st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = 0 ∧
                ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
                  ArenaMono A A' ∧ O.inv A' ∧ A'.exprValid ty ∧
                  HasType envV lctx (A.denoteExpr e) (A'.denoteExpr ty)) → Qup .ret st') →
            ArenaMono AR AU → O.inv AU → gU 6 = g 6 → gU 10 = gD 10 → gU 41 = 0 →
            (∀ k, k ≠ 6 → k ≠ 8 → k ≠ 11 → k ≠ 12 → locU k = locU0 k) →
            AU.exprValid (locU 11) → HasType envV lctx (wrapLet lets bodyExpr) (AU.denoteExpr (locU 11)) →
            PWPn env (fuelN + 1) [.localGet 13, .call FuncId.r2_lctx_restore, .localGet 1, .globalSet 10, .localGet 11, .ret]
              ⟨locU, gU, mU, []⟩ Qup := by
          intro mU gU AU locU Qup hQup hMonoU hInvU hg6U hg10U hg41U hlocUK hresVU hLetTy
          have hl13U : locU 13 = savedCtx := by rw [hlocUK 13 (by decide) (by decide) (by decide) (by decide)]; simp [locU0, setAt, hl13D]
          have hl1U : locU 1 = g 10 := by rw [hlocUK 1 (by decide) (by decide) (by decide) (by decide)]; simp [locU0, setAt, hl1D]
          apply pwpn_localGet; rw [hl13U]
          refine pwpn_call_raw O.hEnv120 decode_spec_120 rfl ?_
          refine ((Proofs.InferAppBinder.PWP.of_wp (r2_lctx_restore_triple env gU mU AU.mem_size savedCtx _ rfl)).to_pwpn fuelN).weaken ?_
          intro _ stR2 ⟨_, hstkR2, hgR2, hszR2, hmemR2⟩ _ resR2 htrR2
          rw [hstkR2] at htrR2; simp only [spec_120, takeResults, Option.some.injEq] at htrR2; rw [← htrR2]
          apply pwpn_localGet; rw [hl1U]; apply pwpn_globalSet; apply pwpn_localGet; apply pwpn_ret
          apply hQup
          intro _ ty htr _; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htr; subst htr
          obtain ⟨AF0, hAF0eV, hAF0eD, hAF0lV, hAF0lD, hInvF0⟩ :=
            O.lctxRestore_arena AU stR2.mem (g 6) hInvU hszR2 hmemR2 (fun _ _ _ => rfl) A.lctx_sp_bound
          have hgEq : setAt gU 6 (g 6) = gU := by funext k; unfold setAt; split <;> simp_all
          have hAF1Aux : ∀ g' : Nat → UInt32, setAt gU 6 (g 6) = g' →
              ∃ AF1 : ArenaValid stR2.mem g' envV lctx,
                AF1.exprValid = AU.exprValid ∧ AF1.denoteExpr = AU.denoteExpr ∧
                AF1.lvlValid = AU.lvlValid ∧ AF1.denoteLevel = AU.denoteLevel ∧ O.inv AF1 := by
            rintro _ rfl; exact ⟨AF0, hAF0eV, hAF0eD, hAF0lV, hAF0lD, hInvF0⟩
          obtain ⟨AF1, hAF1eV, hAF1eD, hAF1lV, hAF1lD, hInvF1⟩ := hAF1Aux gU hgEq
          let gFinal := setAt stR2.globals 10 (g 10)
          have hgFinal : ∀ k, k ≠ 10 → gFinal k = gU k := fun k hk => by simp [gFinal, setAt, hk, hgR2]
          let AFinal := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod AF1 rfl hgFinal (fun _ _ => rfl)
          have hInvFinal : O.inv AFinal := O.inv_wsB AF1 rfl hgFinal (by simp [gFinal, setAt, hFloorEq]) (fun _ _ => rfl) hInvF1
          have hMonoUF : ArenaMono AU AFinal :=
            ⟨fun _ h => ⟨by change AF1.exprValid _; rw [hAF1eV]; exact h, by change AF1.denoteExpr _ = _; rw [hAF1eD]⟩,
             fun _ h => ⟨by change AF1.lvlValid _; rw [hAF1lV]; exact h, by change AF1.denoteLevel _ = _; rw [hAF1lD]⟩⟩
          refine ⟨by simp [setAt, hgR2, hg6U], by simp [setAt], by simp [setAt, hgR2, hg41U],
            AFinal, ArenaMono.trans hMono0R (ArenaMono.trans hMonoU hMonoUF), hInvFinal,
            by change AF1.exprValid _; rw [hAF1eV]; exact hresVU, ?_⟩
          change HasType envV lctx (A.denoteExpr e) (AF1.denoteExpr (locU 11)); rw [hWrap, hAF1eD]; exact hLetTy
        apply pwpn_block
        refine pwpn_loop UInv ?_ ?_
        · refine ⟨rfl, hgR6, hgR10, hgR41, memAgreeOn_refl _ _ _,
            fun k hk6 _ _ _ => by simp only [locU0, setAt, beq_false_of_ne hk6, Bool.false_eq_true, ↓reduceIte],
            by dsimp only; simp only [setAt, show (5 == 11) = false by decide, show (5 == 4) = false by decide,
               Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hl5D]; exact Nat.le_refl _,
            AR, ArenaMono.refl AR, hInvR,
            by dsimp only; simp only [setAt, show (11 == 6) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hAReV]; exact hBodyTyV,
            by dsimp only; simp only [setAt, show (11 == 6) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hAReD]; exact hBodyTyCl, ?_⟩
          dsimp only
          simp only [setAt, show (5 == 11) = false by decide, show (5 == 4) = false by decide,
            show (11 == 6) = false by decide, Bool.false_eq_true,
            beq_self_eq_true, ↓reduceIte, hl5D, hAReD, List.drop_eq_nil_of_le (by rw [hLenC]; exact Nat.le_refl _)]
          exact hBodyHasTy
        · intro s ⟨hstk, hg6U, hg10U, hg41U, hwsU, hlocK, hiLe, A1, hMono1, hInv1, hresV1, hresCl1, hTy1⟩
          rcases s with ⟨sloc, sglob, smem, sstk⟩
          dsimp only at hstk hg6U hg10U hg41U hwsU hlocK hiLe hresV1 hresCl1 hTy1; subst hstk
          have hl1' : sloc 1 = g 10 := by rw [hlocK 1 (by decide) (by decide) (by decide) (by decide)]; simp [locU0, setAt, hl1D]
          have hl2' : sloc 2 = spVals := by rw [hlocK 2 (by decide) (by decide) (by decide) (by decide)]; simp [locU0, setAt, hl2D]
          apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
          · intro hiZ
            have hi0 : (sloc 6).toNat = 0 := by
              simp only [Wasm.boolToU32] at hiZ
              by_cases h : sloc 6 = 0
              · rw [h]; rfl
              · simp [h] at hiZ
            rw [hi0, List.range_zero, List.map_nil, List.drop_zero, letSpineLctx, VExpr.instantiateRevClosed_nil] at hTy1
            exact hUpDone A1 sloc (fun _ h _ => h (Or.inr rfl)) hMono1 hInv1 hg6U hg10U hg41U hlocK hresV1 hTy1
          · intro hiNz
            have hiPos : 0 < (sloc 6).toNat := by
              simp only [Wasm.boolToU32] at hiNz
              have : sloc 6 ≠ 0 := by intro h; rw [h] at hiNz; simp at hiNz
              exact Nat.pos_of_ne_zero (fun h => this (UInt32.toNat_inj.mp h))
            apply pwpn_localGet
            refine pwpn_call_raw O.hEnv212 decode_spec_212 rfl ?_
            refine (exprField_pwp A1 hresV1 28 (by decide) ?_).to_pwpn fuelN
            intro _ resFl htrFl; simp only [spec_212, takeResults, Option.some.injEq] at htrFl; rw [← htrFl]
            simp only [List.cons_append, List.nil_append]
            apply pwpn_i32Const; apply pwpn_i32And; apply pwpn_i32Eqz; apply pwpn_brIf
            · intro hNoFv
              have hBit0 : (smem.read32 (exprAddr (sloc 11) + 28) &&& 1) = 0 := by
                simp only [Wasm.boolToU32] at hNoFv
                by_cases h : (smem.read32 (exprAddr (sloc 11) + 28) &&& 1) = 0
                · exact h
                · simp [h] at hNoFv
              have hCfF := (A1.fvar_eq_zero_iff (sloc 11) hresV1).mp hBit0
              exact hUpDone A1 sloc (fun _ h _ => h (Or.inr rfl)) hMono1 hInv1 hg6U hg10U hg41U hlocK hresV1
                (let_spine_early_exit (by omega) (fun id hid => by rw [← hWrap]; exact hFreshFVar id hid)
                  hresCl1 hCfF hStepsD (sloc 6).toNat (by omega) hTy1)
            · intro _
              apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Sub; apply pwpn_localSet
              have hSubNat : (sloc 6 - 1).toNat = (sloc 6).toNat - 1 := u32_sub1_toNat hiPos
              have hSubLt : (sloc 6 - 1).toNat < (locC 5).toNat := by omega
              have ⟨hA1Eq, hA1Lo, _⟩ := wsB_slot_addr (base := g 10) (idx := sloc 6 - 1) hSpLo (by omega)
              have ⟨hA2Eq, hA2Lo, _⟩ := wsB_slot_addr (base := spVals) (idx := sloc 6 - 1) (by omega) (by omega)
              apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
              simp only [setAt, show (1 == 6) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hl1']
              apply pwpn_i32Load; intro addr1 hEff1 _
              have haddr1 : addr1 = g 10 + ((sloc 6 - 1) <<< (2 &&& 31)) := by simp [effectiveAddr] at hEff1; exact hEff1.2.symm
              subst haddr1
              have hFvRead : smem.read32 (g 10 + ((sloc 6 - 1) <<< (2 &&& 31))) =
                  stR.mem.read32 (g 10 + (UInt32.ofNat (sloc 6 - 1).toNat <<< (2 &&& 31))) := by
                rw [UInt32.ofNat_toNat]; exact (read32_eq_of_memAgreeOn hwsU hA1Lo (by omega) (by omega)).symm
              have hValRead : smem.read32 (spVals + ((sloc 6 - 1) <<< (2 &&& 31))) =
                  stR.mem.read32 (spVals + (UInt32.ofNat (sloc 6 - 1).toNat <<< (2 &&& 31))) := by
                rw [UInt32.ofNat_toNat]; exact (read32_eq_of_memAgreeOn hwsU hA2Lo (by omega) (by omega)).symm
              obtain ⟨hfvV0, hfvD0, hvalV0, hvalD0, hvalCl0⟩ := hSlotsR (sloc 6 - 1).toNat hSubLt
              let fvNode := smem.read32 (g 10 + ((sloc 6 - 1) <<< (2 &&& 31)))
              let valNode := smem.read32 (spVals + ((sloc 6 - 1) <<< (2 &&& 31)))
              have hfvV1 : A1.exprValid fvNode := by dsimp only [fvNode]; rw [hFvRead]; exact (hMono1.1 _ hfvV0).1
              have hfvD1 : A1.denoteExpr fvNode = .fvar (UInt32.ofNat ((g 6).toNat + 1 + (sloc 6 - 1).toNat)) := by
                dsimp only [fvNode]; rw [hFvRead]; exact (hMono1.1 _ hfvV0).2.trans hfvD0
              refine pwpn_call_raw O.hEnv207 decode_spec_207 rfl ?_
              refine (exprField_pwp A1 hfvV1 4 (by decide) ?_).to_pwpn fuelN
              intro _ resFv htrFv; simp only [spec_207, takeResults, Option.some.injEq] at htrFv; rw [← htrFv]
              simp only [List.cons_append, List.nil_append]
              let rFvId := smem.read32 (exprAddr fvNode + 4)
              have hFvIdEq : rFvId = UInt32.ofNat ((g 6).toNat + 1 + (sloc 6 - 1).toNat) := by
                have hns := A1.expr_node_spec fvNode hfvV1; rw [hfvD1] at hns; exact hns.2
              apply pwpn_localSet; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
              simp only [setAt, show (2 == 12) = false by decide, show (2 == 6) = false by decide,
                show (6 == 12) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hl2']
              apply pwpn_i32Load; intro addr2 hEff2 _
              have haddr2 : addr2 = spVals + ((sloc 6 - 1) <<< (2 &&& 31)) := by simp [effectiveAddr] at hEff2; exact hEff2.2.symm
              subst haddr2
              apply pwpn_localSet; apply pwpn_localGet; apply pwpn_localGet
              obtain ⟨spA, bA, hEA, hDA, hPA, hRA, hAbs⟩ := O.abstract1_pwp A1 hInv1 (sloc 11) rFvId hresV1
              refine pwpn_call_raw hEA hDA (by rw [hPA]; rfl) ?_
              simp only [setAt, show (11 == 8) = false by decide, show (11 == 12) = false by decide,
                show (11 == 6) = false by decide, show (12 == 8) = false by decide,
                Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
              refine (hAbs.to_pwpn fuelN).weaken ?_
              intro cA stA hA hokA resA htrA
              rw [hRA] at htrA; obtain ⟨rAbs, rfl⟩ := takeResults_one_eq htrA
              obtain ⟨_, hwsA, hg6A, hg10A, hg41A, AA, hMonoA, hInvA, hrAbsV, hrAbsD⟩ := hA hokA rAbs htrA
              simp only [List.cons_append, List.nil_append]
              apply pwpn_localGet
              have hvalVA : AA.exprValid valNode := by dsimp only [valNode]; rw [hValRead]; exact (hMonoA.1 _ (hMono1.1 _ hvalV0).1).1
              have hvalDA : AA.denoteExpr valNode =
                  VExpr.instantiateRevClosed ((List.range (sloc 6 - 1).toNat).map (fun l => VExpr.fvar (UInt32.ofNat ((g 6).toNat + 1 + l))))
                    0 (lets[(sloc 6 - 1).toNat]'(by omega)).2.2 := by
                dsimp only [valNode]; rw [hValRead]; exact (hMonoA.1 _ (hMono1.1 _ hvalV0).1).2.trans ((hMono1.1 _ hvalV0).2.trans hvalD0)
              obtain ⟨spIn, bIn, hEIn, hDIn, hPIn, hRIn, hInst⟩ := O.instantiate1_pwp AA hInvA rAbs valNode hrAbsV hvalVA
              refine pwpn_call_raw hEIn hDIn (by rw [hPIn]; rfl) ?_
              simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
              refine (hInst.to_pwpn fuelN).weaken ?_
              intro cIn stIn hIn hokIn resIn htrIn
              rw [hRIn] at htrIn; obtain ⟨rNew, rfl⟩ := takeResults_one_eq htrIn
              obtain ⟨_, hwsIn, hg6In, hg10In, hg41In, AIn, hMonoIn, hInvIn, hrNewV, hrNewD⟩ := hIn hokIn rNew htrIn
              simp only [List.cons_append, List.nil_append]
              apply pwpn_localSet; apply pwpn_br
              have hkSucc : (sloc 6 - 1).toNat + 1 = (sloc 6).toNat := by omega
              rw [← hkSucc] at hTy1
              have hStepTy := let_spine_step (show (sloc 6 - 1).toNat < lets.length by omega)
                (by omega) (fun id hid => by rw [← hWrap]; exact hFreshFVar id hid) hresCl1
                (hStepsD (sloc 6 - 1).toNat (by omega)) hTy1
              dsimp only at hStepTy
              have hrNewDEq : AIn.denoteExpr rNew =
                  ((A1.denoteExpr (sloc 11)).abstract1 (UInt32.ofNat ((g 6).toNat + 1 + (sloc 6 - 1).toNat))).instantiate1
                    (VExpr.instantiateRevClosed ((List.range (sloc 6 - 1).toNat).map (fun l => VExpr.fvar (UInt32.ofNat ((g 6).toNat + 1 + l))))
                      0 (lets[(sloc 6 - 1).toNat]'(by omega)).2.2) := by
                rw [hrNewD, hrAbsD, hFvIdEq, hvalDA]
              have hrNewCl : (AIn.denoteExpr rNew).looseBVarRange = 0 := by
                rw [hrNewDEq]; exact lbr_inst_abs_zero hresCl1 (by rw [← hvalD0]; exact hvalCl0)
              have hwsU' : memAgreeOn stR.mem stIn.mem 0x3B000000 (gD 10).toNat := by
                have h1 : memAgreeOn smem stA.mem 0x3B000000 (gD 10).toNat := by rw [← hg10U]; exact hwsA
                have hg10A' : stA.globals 10 = gD 10 := hg10A.trans hg10U
                have h2 : memAgreeOn stA.mem stIn.mem 0x3B000000 (gD 10).toNat := by rw [← hg10A']; exact hwsIn
                exact memAgreeOn_trans hwsU (memAgreeOn_trans h1 h2)
              refine ⟨rfl, hg6In.trans (hg6A.trans hg6U), hg10In.trans (hg10A.trans hg10U),
                hg41In.trans (hg41A.trans hg41U), hwsU',
                fun k hk6 hk8 hk11 hk12 => by simp [setAt, hk6, hk8, hk11, hk12, hlocK k hk6 hk8 hk11 hk12],
                by simp [setAt]; omega,
                AIn, ArenaMono.trans hMono1 (ArenaMono.trans hMonoA hMonoIn), hInvIn,
                by simp [setAt]; exact hrNewV,
                by simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hrNewCl,
                by simp only [setAt, show (6 == 11) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hrNewDEq]; exact hStepTy⟩

end Proofs.CoreDttSound
