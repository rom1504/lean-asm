import Proofs.InferAppBinder.BinderBytecode

/-!
  `Proofs.InferAppBinder.BinderOpsN` — Fuel-Indexed Callee Interface (`BinderOpsN`)
  for `$chk_infer_binder` (func 240, `spec_240`) with recursive callees (`infer_type`,
  `chk_infer_sort`, `ensure_sort`) bound at fuel `n` and realistic below-SP Work Stack B
  framing (`memAgreeOn m st1.mem 0x3B000000 (g 10).toNat`).
-/

namespace Proofs.InferAppBinder

open Wasm Spec Generated.All Generated.Vertical
open Wasm.Hoare (PWPn StatePred CtrlPred)
open Proofs.VerticalCore Proofs.SubstRec Proofs.SubstAbstract

/-- Fuel-indexed callee interface for `$chk_infer_binder` (func 240) at callee fuel bound `n`. -/
structure BinderOpsN (env : ModuleEnv) (envV : VEnv) (n : Nat) where
  hEnv80  : env FuncId.subst_next_epoch = some spec_80
  hEnv118 : env FuncId.r2_lctx_save = some spec_118
  hEnv120 : env FuncId.r2_lctx_restore = some spec_120
  hEnv130 : env FuncId.r2_subst_bvar_leaf = some spec_130
  hEnv131 : env FuncId.r2_inst_rev_closed_rec = some spec_131
  hEnv132 : env FuncId.r2_inst_rev_closed = some spec_132
  hEnv135 : env FuncId.r2_abstract_range_rec = some spec_135
  hEnv136 : env FuncId.r2_abstract_range = some spec_136
  hEnv206 : env FuncId.chk_expr_tag = some spec_206
  hEnv207 : env FuncId.chk_expr_a = some spec_207
  hEnv208 : env FuncId.chk_expr_b = some spec_208
  hEnv209 : env FuncId.chk_expr_c = some spec_209
  hEnv210 : env FuncId.chk_expr_d = some spec_210
  hEnv211 : env FuncId.chk_expr_loose_bvar = some spec_211
  hEnv226 : env FuncId.ensure_sort = some spec_226
  hEnv235 : env FuncId.chk_infer_sort = some spec_235
  hEnv236 : env FuncId.chk_inst_if_loose = some spec_236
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
      PWP env body.instrs ⟨initLocals [a, b, c], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → st1.stack = [] ∧ st1.mem.sizeBytes = m.sizeBytes)
  r2CtxGet_pwp : ∀ (m : ByteMem) (g : Nat → UInt32),
    ∃ spec body, env FuncId.r2_ctx_get = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 0 ∧ spec.numResults = 1 ∧
      PWP env body.instrs ⟨initLocals [], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem = m ∧ st1.globals = g)
  lctxPush_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (nm dom val bi : UInt32), A.exprValid dom → val = 0 →
      ∃ spec body, env FuncId.r2_lctx_push = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 4 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [nm, dom, val, bi], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
            st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            (r ≠ 0 →
              r = g 6 + 1 ∧ st1.globals 6 = r ∧ (g 6).toNat + 1 < 2 ^ 32 ∧
              VLctx.find? lctx r = none ∧
              ∃ A1 : ArenaValid st1.mem st1.globals envV ({ fvarId := r, type := A.denoteExpr dom, val? := none } :: lctx),
                ArenaMono A A1 ∧ inv A1))
  mkFVar_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A → ∀ (fid : UInt32),
    ∃ spec body, env FuncId.expr_mk_fvar = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP env body.instrs ⟨initLocals [fid], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
          st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
          ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
            ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid r ∧ A1.denoteExpr r = .fvar fid)
  mkSort_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (lvl : UInt32), A.lvlValid lvl →
      ∃ spec body, env FuncId.expr_mk_sort = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 1 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [lvl], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid r ∧ A1.denoteExpr r = .sort (A.denoteLevel lvl))
  mkForall_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (nm dom bd bi : UInt32), A.exprValid dom → A.exprValid bd →
      ∃ spec body, env FuncId.expr_mk_forall = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 4 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [nm, dom, bd, bi], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid r ∧
              A1.denoteExpr r = .forallE nm (A.denoteExpr dom) (A.denoteExpr bd) bi)
  lvlSucc_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (l : UInt32), A.lvlValid l →
      ∃ spec body, env FuncId.level_mk_succ = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 1 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [l], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ A1.lvlValid r ∧ A1.denoteLevel r = .succ (A.denoteLevel l))
  lvlEquiv_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (l1 l2 : UInt32), A.lvlValid l1 → A.lvlValid l2 →
      ∃ spec body, env FuncId.level_is_equiv = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 2 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [l1, l2], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ (r ≠ 0 → (A.denoteLevel l1).isEquiv (A.denoteLevel l2)))
  lvlImax_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (l1 l2 : UInt32), A.lvlValid l1 → A.lvlValid l2 →
      ∃ spec body, env FuncId.level_mk_imax = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 2 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [l1, l2], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ A1.lvlValid r ∧
              A1.denoteLevel r = .imax (A.denoteLevel l1) (A.denoteLevel l2))
  -- Fuel-`n` recursive callees
  infer_pwpn : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (e : UInt32), A.exprValid e →
      (A.denoteExpr e).looseBVarRange = 0 →
      0x3B000000 ≤ (g 10).toNat → (g 10).toNat ≤ 0x3BFFFFF0 → (g 41 = 0 ∨ g 41 = 1) →
      (∀ id : VName, (g 6).toNat < id.toNat → (A.denoteExpr e).occursFVar id = false) →
      ∃ spec body, env FuncId.infer_type = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 1 ∧ spec.numResults = 1 ∧
        PWPn env n body.instrs ⟨initLocals [e], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ ty, takeResults 1 st1.stack = some [ty] →
            ty ≠ 0 →
              memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
              st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
              ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
                ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid ty ∧
                (A1.denoteExpr ty).looseBVarRange = 0 ∧
                sizeOf (A1.denoteExpr ty) < 2 ^ 31 ∧
                HasType envV lctx (A.denoteExpr e) (A1.denoteExpr ty))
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
  ensureSort_pwpn : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (e : UInt32), A.exprValid e →
      PWPn env n ensureSortInstrs ⟨initLocals [e], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ u, takeResults 1 st1.stack = some [u] →
          toInt32 u ≥ 0 →
            memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ A1.lvlValid u ∧
              ∀ lctxExt, (∀ id d, VLctx.find? lctx id = some d → VLctx.find? lctxExt id = some d) →
                IsDefEq envV lctxExt (A.denoteExpr e) (.sort (A1.denoteLevel u)))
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

theorem binder_argsValid_of_mono_agree {m1 m2 : ByteMem} {g1 g2 : Nat → UInt32} {envV : VEnv} {lctx : VLctx}
    {A1 : ArenaValid m1 g1 envV lctx} {A2 : ArenaValid m2 g2 envV lctx}
    (hMono : ArenaMono A1 A2) {hi : Nat} (hAg : memAgreeOn m1 m2 0x3B000000 hi)
    {base : UInt32} {k : Nat} {es : List VExpr}
    (hLo : 0x3B000000 ≤ base.toNat) (hHi : base.toNat + k * 4 ≤ hi) (hHi32 : hi ≤ 0x3C000000)
    (hArgs : ArgsValid A1 base k es) : ArgsValid A2 base k es := by
  refine ⟨hArgs.1, hArgs.2.1, hArgs.2.2.1, fun j hj => ?_⟩
  have hLen := hArgs.1
  have hAddr : (base + UInt32.ofNat (j * 4)).toNat = base.toNat + j * 4 := by
    rw [UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
  rw [(read32_eq_of_memAgreeOn hAg (by omega) (by omega) (by omega)).symm]
  have ⟨hv, hd⟩ := hArgs.2.2.2 j hj
  exact ⟨(hMono.1 _ hv).1, (hMono.1 _ hv).2.trans hd⟩

theorem occursFVar_wrapBinder_sub {bs : List (VName × VExpr × UInt32)} {bodyExpr : VExpr}
    {isForall : UInt32} {id : VName}
    (h : (if isForall != 0 then wrapForall bs bodyExpr else wrapLam bs bodyExpr).occursFVar id = false) :
    (∀ (j : Nat) (hj : j < bs.length), (bs[j]'hj).2.1.occursFVar id = false) ∧
    bodyExpr.occursFVar id = false := by
  induction bs with
  | nil =>
    by_cases hF : (isForall != 0) = true <;> simp [hF, wrapForall, wrapLam] at h
    · exact ⟨(fun j hj => nomatch hj), h⟩
    · exact ⟨(fun j hj => nomatch hj), h⟩
  | cons hd tl ih =>
    rcases hd with ⟨nm, dom, bi⟩
    by_cases hF : (isForall != 0) = true
    · simp only [hF, ↓reduceIte, wrapForall, VExpr.occursFVar, Bool.or_eq_false_iff] at h
      obtain ⟨hTl, hBd⟩ := ih (by simp only [hF, ↓reduceIte]; exact h.2)
      refine ⟨fun j hj => ?_, hBd⟩
      cases j with
      | zero => exact h.1
      | succ j' => exact hTl j' (by simpa using hj)
    · simp only [hF, Bool.false_eq_true, ↓reduceIte, wrapLam, VExpr.occursFVar, Bool.or_eq_false_iff] at h
      obtain ⟨hTl, hBd⟩ := ih (by simp only [hF, Bool.false_eq_true, ↓reduceIte]; exact h.2)
      refine ⟨fun j hj => ?_, hBd⟩
      cases j with
      | zero => exact h.1
      | succ j' => exact hTl j' (by simpa using hj)

theorem lbr_wrapBinder_sub {bs : List (VName × VExpr × UInt32)} {bodyExpr : VExpr}
    {isForall : UInt32}
    (h : (if isForall != 0 then wrapForall bs bodyExpr else wrapLam bs bodyExpr).looseBVarRange = 0) :
    (∀ (j : Nat) (hj : j < bs.length), (bs[j]'hj).2.1.looseBVarRange ≤ j) ∧
    bodyExpr.looseBVarRange ≤ bs.length := by
  have aux : ∀ (xs : List (VName × VExpr × UInt32)) (d : Nat),
      (if isForall != 0 then wrapForall xs bodyExpr else wrapLam xs bodyExpr).looseBVarRange ≤ d →
      (∀ (j : Nat) (hj : j < xs.length), (xs[j]'hj).2.1.looseBVarRange ≤ d + j) ∧
      bodyExpr.looseBVarRange ≤ d + xs.length := by
    intro xs; induction xs with
    | nil =>
      intro d hd; by_cases hF : (isForall != 0) = true <;> simp [hF, wrapForall, wrapLam] at hd
      · exact ⟨(fun j hj => nomatch hj), hd⟩
      · exact ⟨(fun j hj => nomatch hj), hd⟩
    | cons hd tl ih =>
      intro d hle; rcases hd with ⟨nm, dom, bi⟩
      by_cases hF : (isForall != 0) = true
      · simp only [hF, ↓reduceIte, wrapForall, VExpr.looseBVarRange, Nat.max_le] at hle
        obtain ⟨h1, h2⟩ := ih (d + 1) (by simp only [hF, ↓reduceIte]; omega)
        refine ⟨fun j hj => ?_, by simp only [List.length_cons]; omega⟩
        cases j with
        | zero => exact hle.1
        | succ j' => exact Nat.le_trans (h1 j' (by simpa using hj)) (by omega)
      · simp only [hF, Bool.false_eq_true, ↓reduceIte, wrapLam, VExpr.looseBVarRange, Nat.max_le] at hle
        obtain ⟨h1, h2⟩ := ih (d + 1) (by simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega)
        refine ⟨fun j hj => ?_, by simp only [List.length_cons]; omega⟩
        cases j with
        | zero => exact hle.1
        | succ j' => exact Nat.le_trans (h1 j' (by simpa using hj)) (by omega)
  simpa using aux bs 0 (by omega)

theorem binder_lbr_inst_le (args : List VExpr) (hCl : ∀ x ∈ args, x.looseBVarRange = 0) :
    ∀ (e : VExpr) (d : Nat), (VExpr.instantiateRevClosed args d e).looseBVarRange ≤ max d (e.looseBVarRange - args.length)
  | .bvar idx, d => by
    simp only [VExpr.instantiateRevClosed, VExpr.looseBVarRange]
    by_cases hlt : idx < d
    · simp only [hlt, ↓reduceIte, VExpr.looseBVarRange]; omega
    · simp only [hlt, ↓reduceIte]
      by_cases hk : idx - d < args.length
      · simp only [hk, ↓reduceDIte]
        have hmem := List.getElem_mem (l := args) (n := args.length - 1 - (idx - d)) (by omega)
        rw [hCl _ hmem]; omega
      · simp only [hk, ↓reduceDIte, VExpr.looseBVarRange]; omega
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .litNat _ _ _, _ | .litStr _, _ => by
    simp [VExpr.instantiateRevClosed, VExpr.looseBVarRange]
  | .app f a, d => by
    have hf := binder_lbr_inst_le args hCl f d
    have ha := binder_lbr_inst_le args hCl a d
    simp only [VExpr.instantiateRevClosed, VExpr.looseBVarRange]
    exact Nat.max_le.mpr ⟨Nat.le_trans hf (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.sub_le_sub_right (Nat.le_max_left _ _) _) (Nat.le_max_right _ _)⟩),
      Nat.le_trans ha (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.sub_le_sub_right (Nat.le_max_right _ _) _) (Nat.le_max_right _ _)⟩)⟩
  | .lam _ dm b _, d | .forallE _ dm b _, d => by
    have hd := binder_lbr_inst_le args hCl dm d
    have hb := binder_lbr_inst_le args hCl b (d + 1)
    simp only [VExpr.instantiateRevClosed, VExpr.looseBVarRange]
    refine Nat.max_le.mpr ⟨Nat.le_trans hd (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.sub_le_sub_right (Nat.le_max_left _ _) _) (Nat.le_max_right _ _)⟩), ?_⟩
    have hb1 : (VExpr.instantiateRevClosed args (d + 1) b).looseBVarRange - 1 ≤ max d ((b.looseBVarRange - 1) - args.length) := by
      have : max (d + 1) (b.looseBVarRange - args.length) - 1 ≤ max d ((b.looseBVarRange - 1) - args.length) := by
        simp only [Nat.max_def]; split <;> split <;> omega
      exact Nat.le_trans (Nat.sub_le_sub_right hb 1) this
    exact Nat.le_trans hb1 (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.sub_le_sub_right (Nat.le_max_right _ _) _) (Nat.le_max_right _ _)⟩)
  | .letE _ t v b, d => by
    have ht := binder_lbr_inst_le args hCl t d
    have hv := binder_lbr_inst_le args hCl v d
    have hb := binder_lbr_inst_le args hCl b (d + 1)
    simp only [VExpr.instantiateRevClosed, VExpr.looseBVarRange]
    refine Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨Nat.le_trans ht (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.sub_le_sub_right (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) _) (Nat.le_max_right _ _)⟩),
       Nat.le_trans hv (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.sub_le_sub_right (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) _) (Nat.le_max_right _ _)⟩)⟩, ?_⟩
    have hb1 : (VExpr.instantiateRevClosed args (d + 1) b).looseBVarRange - 1 ≤ max d ((b.looseBVarRange - 1) - args.length) := by
      have : max (d + 1) (b.looseBVarRange - args.length) - 1 ≤ max d ((b.looseBVarRange - 1) - args.length) := by
        simp only [Nat.max_def]; split <;> split <;> omega
      exact Nat.le_trans (Nat.sub_le_sub_right hb 1) this
    exact Nat.le_trans hb1 (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.sub_le_sub_right (Nat.le_max_right _ _) _) (Nat.le_max_right _ _)⟩)
  | .proj _ _ inn, d | .mdata inn, d => by
    have hi := binder_lbr_inst_le args hCl inn d
    simp only [VExpr.instantiateRevClosed, VExpr.looseBVarRange] at hi ⊢; exact hi

theorem binder_occursFVar_inst (fid : VName) (fvs : List VExpr)
    (hfvs : ∀ x ∈ fvs, x.occursFVar fid = false) :
    ∀ (e : VExpr) (d : Nat), e.occursFVar fid = false →
      (VExpr.instantiateRevClosed fvs d e).occursFVar fid = false
  | .bvar idx, d, _ => by
    simp only [VExpr.instantiateRevClosed]
    by_cases hlt : idx < d
    · simp [hlt, VExpr.occursFVar]
    · simp only [hlt, ↓reduceIte]
      by_cases hk : idx - d < fvs.length
      · simp only [hk, ↓reduceDIte]; exact hfvs _ (List.getElem_mem _)
      · simp [hk, VExpr.occursFVar]
  | .fvar _, _, h | .sort _, _, h | .const _ _, _, h | .litNat _ _ _, _, h | .litStr _, _, h => h
  | .app f a, d, h => by
    simp only [VExpr.occursFVar, Bool.or_eq_false_iff] at h
    simp only [VExpr.instantiateRevClosed, VExpr.occursFVar, Bool.or_eq_false_iff]
    exact ⟨binder_occursFVar_inst fid fvs hfvs f d h.1, binder_occursFVar_inst fid fvs hfvs a d h.2⟩
  | .lam _ dm b _, d, h | .forallE _ dm b _, d, h => by
    simp only [VExpr.occursFVar, Bool.or_eq_false_iff] at h
    simp only [VExpr.instantiateRevClosed, VExpr.occursFVar, Bool.or_eq_false_iff]
    exact ⟨binder_occursFVar_inst fid fvs hfvs dm d h.1, binder_occursFVar_inst fid fvs hfvs b (d + 1) h.2⟩
  | .letE _ t v b, d, h => by
    simp only [VExpr.occursFVar, Bool.or_eq_false_iff] at h
    simp only [VExpr.instantiateRevClosed, VExpr.occursFVar, Bool.or_eq_false_iff]
    exact ⟨⟨binder_occursFVar_inst fid fvs hfvs t d h.1.1, binder_occursFVar_inst fid fvs hfvs v d h.1.2⟩,
      binder_occursFVar_inst fid fvs hfvs b (d + 1) h.2⟩
  | .proj _ _ inn, d, h | .mdata inn, d, h =>
    binder_occursFVar_inst fid fvs hfvs inn d h

end Proofs.InferAppBinder
