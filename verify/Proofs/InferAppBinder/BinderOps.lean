import Proofs.InferAppBinder.BinderLoops
import Proofs.SubstAbstract

/-!
  `Proofs.InferAppBinder.BinderOps` — Modular Callee Interface & Frame Helpers for
  `$chk_infer_binder` (func 240):
  - `ArenaMono`: monotonic arena extension (in both `exprValid` and `lvlValid`)
  - `workStackBAgree`, `wsB_slot_addr`: Work Stack B `[0x3B000000, 0x3C000000)` framing
  - `BinderOps`: modular interface for arena/level/lctx-push constructors + recursive `infer_type`/`whnf`
    (ZERO assumed substitution or abstraction: `chk_inst_if_loose` -> `SubstRec` and
    `r2_abstract_range` -> `SubstAbstract` are proved directly from real Wasm32 bytecode!)
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec Proofs.SubstAbstract

/-- Monotonic arena extension in both expression and level arenas. -/
def ArenaMono {m1 m2 : ByteMem} {g1 g2 : Nat → UInt32} {envV : VEnv} {lctx1 lctx2 : VLctx}
    (A1 : ArenaValid m1 g1 envV lctx1) (A2 : ArenaValid m2 g2 envV lctx2) : Prop :=
  (∀ e, A1.exprValid e → A2.exprValid e ∧ A2.denoteExpr e = A1.denoteExpr e) ∧
  (∀ l, A1.lvlValid l → A2.lvlValid l ∧ A2.denoteLevel l = A1.denoteLevel l)

theorem ArenaMono.refl {m g envV lctx} (A : ArenaValid m g envV lctx) : ArenaMono A A :=
  ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩

theorem ArenaMono.trans {m1 m2 m3 g1 g2 g3 envV lctx1 lctx2 lctx3}
    {A1 : ArenaValid m1 g1 envV lctx1} {A2 : ArenaValid m2 g2 envV lctx2}
    {A3 : ArenaValid m3 g3 envV lctx3}
    (h12 : ArenaMono A1 A2) (h23 : ArenaMono A2 A3) : ArenaMono A1 A3 :=
  ⟨fun e he => let ⟨h2, hd2⟩ := h12.1 e he; let ⟨h3, hd3⟩ := h23.1 e h2; ⟨h3, hd3.trans hd2⟩,
   fun l hl => let ⟨h2, hd2⟩ := h12.2 l hl; let ⟨h3, hd3⟩ := h23.2 l h2; ⟨h3, hd3.trans hd2⟩⟩

theorem ArenaMono.of_arenaExt {m1 m2 g1 g2 envV lctx}
    {A1 : ArenaValid m1 g1 envV lctx} {A2 : ArenaValid m2 g2 envV lctx}
    (h : ArenaExt A1 A2) : ArenaMono A1 A2 :=
  ⟨h.1, fun l hl => ⟨by rw [h.2.1]; exact hl, by rw [h.2.2]⟩⟩

/-- Agreement on Work Stack B (`[0x3B000000, 0x3C000000)`). -/
def workStackBAgree (m1 m2 : ByteMem) : Prop :=
  ∀ x : UInt32, 0x3B000000 ≤ x.toNat → x.toNat < 0x3C000000 → m2.read8 x = m1.read8 x

theorem workStackBAgree_refl (m : ByteMem) : workStackBAgree m m := fun _ _ _ => rfl

theorem workStackBAgree_trans {m1 m2 m3 : ByteMem}
    (h12 : workStackBAgree m1 m2) (h23 : workStackBAgree m2 m3) :
    workStackBAgree m1 m3 := fun x h1 h2 => (h23 x h1 h2).trans (h12 x h1 h2)

theorem read32_eq_of_workStackBAgree {m1 m2 : ByteMem} (h : workStackBAgree m1 m2)
    {a : UInt32} (hlo : 0x3B000000 ≤ a.toNat) (hhi : a.toNat + 4 ≤ 0x3C000000) :
    m2.read32 a = m1.read32 a :=
  (read32_eq_of_memAgreeOn (fun x hx1 hx2 => (h x hx1 hx2).symm) hlo hhi (by omega)).symm

/-- Address arithmetic helper for `base + (idx <<< 2)` inside Work Stack B. -/
theorem wsB_slot_addr {base idx : UInt32}
    (hlo : 0x3B000000 ≤ base.toNat) (hhi : base.toNat + (idx.toNat + 1) * 4 ≤ 0x3C000000) :
    (base + (idx <<< (2 &&& 31))).toNat = base.toNat + idx.toNat * 4 ∧
    0x3B000000 ≤ (base + (idx <<< (2 &&& 31))).toNat ∧
    (base + (idx <<< (2 &&& 31))).toNat + 4 ≤ 0x3C000000 := by
  have hsh : (idx <<< (2 &&& 31)).toNat = idx.toNat * 4 := by
    rw [UInt32.toNat_shiftLeft]
    have h2 : ((2 : UInt32) &&& 31).toNat % 32 = 2 := by decide
    rw [h2, Nat.shiftLeft_eq]; omega
  have hadd : (base + (idx <<< (2 &&& 31))).toNat = base.toNat + idx.toNat * 4 := by
    rw [UInt32.toNat_add, hsh]; omega
  exact ⟨hadd, by omega, by omega⟩

theorem u32_sub1_toNat {x : UInt32} (hpos : 0 < x.toNat) : (x - 1).toNat = x.toNat - 1 := by
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have hle : (1 : UInt32) ≤ x := by show (1 : UInt32).toNat ≤ x.toNat; omega
  rw [UInt32.toNat_sub_of_le x 1 hle, h1]

/-- Modular callee interface for `$chk_infer_binder` (func 240):
    - All checker helpers (`chk_expr_*`, `r2_lctx_save`, `r2_lctx_restore`, `chk_lctx_cleanup`,
      `chk_inst_if_loose`, `r2_inst_rev_closed`, `r2_inst_rev_closed_rec`, `r2_abstract_range`,
      `r2_abstract_range_rec`, `ensure_sort`, `chk_infer_sort`) are verified directly from their
      real `spec_*` bytecodes!
    - Arena/level/lctx constructors and recursive checker steps (`infer_type`, `whnf`) are
      provided cleanly here. -/
structure BinderOps (env : ModuleEnv) (envV : VEnv) where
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
  inv_wsB : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx : VLctx} (A : ArenaValid m g envV lctx)
    (hsz : m'.sizeBytes = m.sizeBytes) (hg : ∀ k, k ≠ 10 → g' k = g k)
    (hmem : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → m'.read8 x = m.read8 x),
    inv A → inv (Proofs.InferAppBinder.ArenaValid.of_workStackB_mod A hsz hg hmem)
  substCtor : ∀ (lctx : VLctx) (_m0 : ByteMem) (_g0 : Nat → UInt32) (roBase : UInt32) (roLen : Nat),
    SubstCtorContract env envV lctx roBase roLen
  substCtor_init : ∀ {m g lctx} (A : ArenaValid m g envV lctx) (roBase : UInt32) (roLen : Nat),
    inv A → (substCtor lctx m g roBase roLen).inv A
  substCtor_out : ∀ {m0 g0 m1 g1 lctx} (A1 : ArenaValid m1 g1 envV lctx) (roBase : UInt32) (roLen : Nat),
    (substCtor lctx m0 g0 roBase roLen).inv A1 →
    inv A1 ∧ workStackBAgree m0 m1 ∧ g1 6 = g0 6 ∧ g1 10 = g0 10 ∧ g1 41 = g0 41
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
            st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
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
          st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
          st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
          ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
            ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid r ∧ A1.denoteExpr r = .fvar fid)
  mkSort_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (lvl : UInt32), A.lvlValid lvl →
      ∃ spec body, env FuncId.expr_mk_sort = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 1 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [lvl], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid r ∧ A1.denoteExpr r = .sort (A.denoteLevel lvl))
  mkForall_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (nm dom bd bi : UInt32), A.exprValid dom → A.exprValid bd →
      ∃ spec body, env FuncId.expr_mk_forall = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 4 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [nm, dom, bd, bi], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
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
            st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ A1.lvlValid r ∧ A1.denoteLevel r = .succ (A.denoteLevel l))
  lvlEquiv_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (l1 l2 : UInt32), A.lvlValid l1 → A.lvlValid l2 →
      ∃ spec body, env FuncId.level_is_equiv = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 2 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [l1, l2], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ (r ≠ 0 → (A.denoteLevel l1).isEquiv (A.denoteLevel l2)))
  lvlImax_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (l1 l2 : UInt32), A.lvlValid l1 → A.lvlValid l2 →
      ∃ spec body, env FuncId.level_mk_imax = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 2 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [l1, l2], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ A1.lvlValid r ∧
              A1.denoteLevel r = .imax (A.denoteLevel l1) (A.denoteLevel l2))
  infer_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (e : UInt32), A.exprValid e →
      ∃ spec body, env FuncId.infer_type = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 1 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [e], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ ty, takeResults 1 st1.stack = some [ty] →
            st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            (ty ≠ 0 → ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid ty ∧
              (A1.denoteExpr ty).looseBVarRange = 0 ∧
              sizeOf (A1.denoteExpr ty) < 2 ^ 31 ∧
              HasType envV lctx (A.denoteExpr e) (A1.denoteExpr ty)))
  whnf_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (e : UInt32), A.exprValid e →
      ∃ spec body, env FuncId.whnf = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 1 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [e], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            (r ≠ 0 → ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid r ∧
              ∀ lctxExt, (∀ id d, VLctx.find? lctx id = some d → VLctx.find? lctxExt id = some d) →
                IsDefEq envV lctxExt (A.denoteExpr e) (A1.denoteExpr r)))
  lctxRestore_arena : ∀ {m g lctx0 lctxExt} (Aext : ArenaValid m g envV lctxExt) (m' : ByteMem)
    (lctxBase : UInt32),
    m'.sizeBytes = m.sizeBytes →
    (∀ x : UInt32, (x.toNat < 0x2C ∨ 0x38 ≤ x.toNat) → m'.read8 x = m.read8 x) →
    (∀ id : UInt32, id ≠ 0 → id ≤ lctxBase → VLctx.find? lctx0 id = VLctx.find? lctxExt id) →
    lctxBase.toNat ≤ Kernel.lctxMaxEntries →
    ∃ A0 : ArenaValid m' (setAt g 6 lctxBase) envV lctx0,
      A0.exprValid = Aext.exprValid ∧ A0.denoteExpr = Aext.denoteExpr ∧
      A0.lvlValid = Aext.lvlValid ∧ A0.denoteLevel = Aext.denoteLevel ∧
      inv A0

theorem ofNat_toNat_lt {k : Nat} (hk : k < 2 ^ 32) : (UInt32.ofNat k).toNat = k := by
  simp [UInt32.ofNat, UInt32.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

/-- `$ensure_sort` (func 226) with full `BinderOps` framing (`workStackBAgree`, `g 6/10/41`, `O.inv`). -/
theorem ensure_sort_ops_pwp
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : BinderOps env envV) {m g} (A : ArenaValid m g envV lctx) (hInv : O.inv A)
    (e : UInt32) (heV : A.exprValid e) :
    PWP env ensureSortInstrs ⟨initLocals [e], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) →
        ∀ lvl, takeResults 1 st'.stack = some [lvl] →
          st'.mem.sizeBytes = m.sizeBytes ∧
          (toInt32 lvl ≥ 0 →
            workStackBAgree m st'.mem ∧
            st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
            ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
              ArenaMono A A' ∧ O.inv A' ∧ A'.lvlValid lvl ∧
              ∀ lctxExt, (∀ id d, VLctx.find? lctx id = some d → VLctx.find? lctxExt id = some d) →
                IsDefEq envV lctxExt (A.denoteExpr e) (.sort (A'.denoteLevel lvl)))) := by
  have hNeg1 : ¬ (toInt32 (0xFFFFFFFF : UInt32) ≥ 0) := by decide
  unfold ensureSortInstrs
  apply pwp_localGet; apply pwp_i32Eqz
  apply pwp_ifElse
  · intro he0
    have heEq0 : e = 0 := by simp [Wasm.VCG.initLocals_zero, Wasm.boolToU32] at he0; exact he0
    exact absurd heEq0 (A.expr_valid_ne0 e heV)
  · intro _
    apply pwp_nil; apply pwp_localGet
    obtain ⟨spW, bdW, hEW, hDW, hPW, hRW, hPwpW⟩ := O.whnf_pwp A hInv e heV
    refine pwp_call hEW hDW (by rw [hPW]; rfl) ?_
    simp only [Wasm.VCG.initLocals_zero, List.nil_append]
    refine hPwpW.weaken ?_
    intro c1 st1 h1 hok1 res1 htr1
    rw [hRW] at htr1
    obtain ⟨w, rfl⟩ := takeResults_one_eq htr1
    obtain ⟨hsz1, hws1, hg61, hg101, hg411, hWOk⟩ := h1 hok1 w htr1
    simp only [List.cons_append, List.nil_append]
    apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz
    apply pwp_ifElse
    · intro _
      apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const
      obtain ⟨spE, bdE, hEE, hDE, hPE, hRE, hPwpE⟩ := O.setError_pwp st1.mem st1.globals 5 e 0
      refine pwp_call hEE hDE (by rw [hPE]; rfl) ?_
      simp only [setAt, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
        Wasm.VCG.initLocals_zero, List.nil_append]
      refine hPwpE.weaken ?_
      intro cE stE hE hokE resE htrE
      have hEmp : resE = [] := by rw [hRE] at htrE; simp [takeResults] at htrE; exact htrE
      have hszE := (hE hokE).2
      subst hEmp; simp only [List.nil_append]
      apply pwp_i32Const; apply pwp_ret
      intro _ lvl htr; simp [takeResults] at htr; subst htr
      exact ⟨hszE.trans hsz1, fun hge => absurd hge hNeg1⟩
    · intro hwNz
      have hwNe0 : w ≠ 0 := by intro h; subst h; simp [setAt, Wasm.boolToU32] at hwNz
      obtain ⟨A1, hExt1, hInv1, hwV, hDefEq⟩ := hWOk hwNe0
      apply pwp_nil; apply pwp_localGet
      refine pwp_call O.hEnv206 decode_spec_206 rfl ?_
      simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
      refine exprField_pwp A1 hwV 0 (by decide) ?_
      intro _ resT2 htrT2
      obtain ⟨tag2, rfl⟩ := takeResults_one_eq htrT2
      change takeResults 1 [st1.mem.read32 (exprAddr w + 0)] = some [tag2] at htrT2
      simp [takeResults] at htrT2; subst htrT2
      simp only [List.cons_append, List.nil_append]
      apply pwp_i32Const; apply pwp_i32Eq
      apply pwp_ifElse
      · intro hTag2
        have hTag2Eq : st1.mem.read32 (exprAddr w) = 2 := by simp [Wasm.boolToU32] at hTag2; exact hTag2
        apply pwp_localGet
        refine pwp_call O.hEnv207 decode_spec_207 rfl ?_
        simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
        refine exprField_pwp A1 hwV 4 (by decide) ?_
        intro _ resA2 htrA2
        obtain ⟨lvl2, rfl⟩ := takeResults_one_eq htrA2
        change takeResults 1 [st1.mem.read32 (exprAddr w + 4)] = some [lvl2] at htrA2
        simp [takeResults] at htrA2; subst htrA2
        simp only [List.cons_append, List.nil_append]
        apply pwp_ret
        intro _ lvl' htr'; simp [takeResults] at htr'; subst htr'
        have hns := A1.expr_node_spec w hwV
        cases hdw : A1.denoteExpr w <;> simp [hdw] at hns <;> try (rw [hns.1] at hTag2Eq; cases hTag2Eq)
        obtain ⟨_, hlvlV, hlvlD⟩ := hns
        exact ⟨hsz1, fun _ => ⟨hws1, hg61, hg101, hg411, A1, hExt1, hInv1, hlvlV,
          fun lctxExt hSub => by have h := hDefEq lctxExt hSub; rw [hdw, ← hlvlD] at h; exact h⟩⟩
      · intro _
        apply pwp_nil; apply pwp_i32Const; apply pwp_localGet; apply pwp_localGet
        obtain ⟨spE, bdE, hEE, hDE, hPE, hRE, hPwpE⟩ := O.setError_pwp st1.mem st1.globals 5 e w
        refine pwp_call hEE hDE (by rw [hPE]; rfl) ?_
        simp only [setAt, show (0 == 1) = false by decide, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, Wasm.VCG.initLocals_zero, List.nil_append]
        refine hPwpE.weaken ?_
        intro cE stE hE hokE resE htrE
        have hEmp : resE = [] := by rw [hRE] at htrE; simp [takeResults] at htrE; exact htrE
        have hszE := (hE hokE).2
        subst hEmp; simp only [List.nil_append]
        apply pwp_i32Const; apply pwp_nil
        intro _ lvl htr; simp [takeResults] at htr; subst htr
        exact ⟨hszE.trans hsz1, fun hge => absurd hge hNeg1⟩

/-- `$chk_infer_sort` (func 235) with full `BinderOps` framing. -/
theorem chk_infer_sort_ops_pwp
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : BinderOps env envV) {m g} (A : ArenaValid m g envV lctx) (hInv : O.inv A)
    (e : UInt32) (heV : A.exprValid e) :
    PWP env chkInferSortInstrs ⟨initLocals [e], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) →
        ∀ lvl, takeResults 1 st'.stack = some [lvl] →
          st'.mem.sizeBytes = m.sizeBytes ∧
          (toInt32 lvl ≥ 0 →
            workStackBAgree m st'.mem ∧
            st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
            ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
              ArenaMono A A' ∧ O.inv A' ∧ A'.lvlValid lvl ∧
              HasType envV lctx (A.denoteExpr e) (.sort (A'.denoteLevel lvl)))) := by
  have hNeg1 : ¬ (toInt32 (0xFFFFFFFF : UInt32) ≥ 0) := by decide
  unfold chkInferSortInstrs
  apply pwp_localGet
  obtain ⟨spI, bdI, hEI, hDI, hPI, hRI, hPwpI⟩ := O.infer_pwp A hInv e heV
  refine pwp_call hEI hDI (by rw [hPI]; rfl) ?_
  simp only [Wasm.VCG.initLocals_zero, List.nil_append]
  refine hPwpI.weaken ?_
  intro c1 st1 h1 hok1 res1 htr1
  rw [hRI] at htr1
  obtain ⟨ty, rfl⟩ := takeResults_one_eq htr1
  obtain ⟨hsz1, hws1, hg61, hg101, hg411, hIOk⟩ := h1 hok1 ty htr1
  simp only [List.cons_append, List.nil_append]
  apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz
  apply pwp_ifElse
  · intro _; apply pwp_i32Const; apply pwp_ret
    intro _ lvl htr; simp [takeResults] at htr; subst htr
    exact ⟨hsz1, fun hge => absurd hge hNeg1⟩
  · intro htyNz
    have htyNe0 : ty ≠ 0 := by intro h; subst h; simp [setAt, Wasm.boolToU32] at htyNz
    obtain ⟨A1, hExt1, hInv1, htyV, _, _, hHasTy⟩ := hIOk htyNe0
    apply pwp_nil; apply pwp_localGet
    refine pwp_call O.hEnv226 decode_spec_226 rfl ?_
    simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
    refine (ensure_sort_ops_pwp O A1 hInv1 ty htyV).weaken ?_
    intro c2 st2 h2 hok2 res2 htr2
    obtain ⟨lvl, rfl⟩ := takeResults_one_eq htr2
    obtain ⟨hsz2, hSOk⟩ := h2 hok2 lvl htr2
    simp only [List.cons_append, List.nil_append]
    apply pwp_nil
    intro _ lvl' htr'; simp [takeResults] at htr'; subst htr'
    refine ⟨hsz2.trans hsz1, fun hge => ?_⟩
    obtain ⟨hws2, hg62, hg102, hg412, A2, hExt2, hInv2, hlvlV, hDefEq⟩ := hSOk hge
    exact ⟨workStackBAgree_trans hws1 hws2,
      hg62.trans hg61, hg102.trans hg101, hg412.trans hg411,
      A2, ArenaMono.trans hExt1 hExt2, hInv2, hlvlV,
      HasType.conv hHasTy (hDefEq lctx (fun _ _ h => h)) (HasType.sort (A2.denoteLevel lvl))⟩

theorem fvarRange_succ (fvarBase i : Nat) :
    (List.range (i + 1)).map (fun j => VExpr.fvar (UInt32.ofNat (fvarBase + 1 + j))) =
    (List.range i).map (fun j => VExpr.fvar (UInt32.ofNat (fvarBase + 1 + j))) ++
      [VExpr.fvar (UInt32.ofNat (fvarBase + 1 + i))] := by
  rw [List.range_succ, List.map_append, List.map_singleton]

theorem spineLctx_find_old (lctx : VLctx) (fvarBase : Nat) (bs : List (VName × VExpr × UInt32))
    (m : Nat) (hBnd : fvarBase + m < 2 ^ 32) (id : UInt32) (hle : id.toNat ≤ fvarBase) :
    VLctx.find? (spineLctx lctx fvarBase bs m) id = VLctx.find? lctx id := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold spineLctx
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split
    · rename_i hk
      change VLctx.find? ({ fvarId := UInt32.ofNat (fvarBase + 1 + k), type := _, val? := none } ::
        spineLctx lctx fvarBase bs k) id = VLctx.find? lctx id
      have hne : (UInt32.ofNat (fvarBase + 1 + k) == id) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro heq
        have := congrArg UInt32.toNat heq
        rw [ofNat_toNat_lt (by omega)] at this; omega
      unfold VLctx.find?
      simp only [List.find?_cons, hne]
      exact ih (by omega)
    · exact ih (by omega)

end Proofs.InferAppBinder
