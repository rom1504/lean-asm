import Proofs.ParAcyclicity.LoopStep
import Proofs.ParAcyclicity.NameMkStr

namespace Proofs.ParAcyclicity

open Wasm Kernel Generated Generated.Deep Proofs.LevelOrder

private theorem eval_par_loop_sound {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {root maxDecl spBase : UInt32} :
    ∀ fuel (S : UInt32 → Prop) (st : ByteState) (ctrl : Control) (st' : ByteState),
      ParLoopInv E root maxDecl spBase S st →
      byteEvalInstr env fuel (.loop .empty parExprDeclsLtLoopBody) st = .ok ctrl st' →
      (ctrl = .br 0 ∧ AllDeclsLt E maxDecl root ∧ CacheValid E st'.mem ∧
        st'.locals 2 = spBase ∧ st'.stack = []) ∨
      ctrl = .br 1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [byteEvalInstr] at h
  | succ f ih =>
    intro S st ctrl st' hinv h
    simp only [byteEvalInstr] at h
    cases hb : byteEvalInstrs env f parExprDeclsLtLoopBody st with
    | trap _ => simp [hb] at h
    | ok cb stb =>
      simp only [hb] at h
      rcases par_loop_body_step H hinv hb with
        ⟨rfl, hall, hcv, hloc2, hstk⟩ | ⟨rfl, S', hinv'⟩ | rfl
      · cases h; exact Or.inl ⟨rfl, hall, hcv, hloc2, hstk⟩
      · exact ih S' stb ctrl st' hinv' h
      · cases h; exact Or.inr rfl

-- =============================================================================
-- 7. Flagship Parallel Acyclicity Soundness Theorems
-- =============================================================================

/--
  **Flagship Theorem (`$par_expr_decls_lt` Parallel Acyclicity Soundness — 606 bytes of real Wasm32 bytecode
  over unified `ByteMem`, with ALL 5 `chk_expr_*` callees discharged against real bytecode):**
  Whenever executing the exact decoded 583-byte traversal & `return 1` prefix of
  `rawBody_par_expr_decls_lt` (the ONLY path in `$par_expr_decls_lt` that can return `1`, since
  the remaining 23 bytes are `(memory.fill 0x38400000 0 0x00400000)` + `return 0` on `$fail`)
  returns `.ok .ret st'` with `st'.stack = [1]` starting from a sound monotonic DAG cache
  `CacheValid E mem`, faithful Expr Arena Seg 0 `MemMatchesExprGraph E mem`, and valid Work Stack B
  pointer `0x3B000000 ≤ spBase ≤ 0x3BFFFFF0`:

  1. **Strict Acyclicity / Non-Forward-Reference (`AllDeclsLt E maxDecl root`)**:
     Every `Const` (tag 3), `Proj` (tag 10), `LitNat` (tag 8), and `LitStr` (tag 9) reachable
     from `root` resolves to a declaration ID strictly in `(0, maxDecl)`!
  2. **Monotonic Cache Soundness Preservation (`CacheValid E st'.mem`)**:
     All entries in the 4 MiB monotonic DAG cache `[0x38400000..0x387FFFF8]` remain sound
     for subsequent declarations!
  3. **Work Stack Restoration**: `$g_sp_b` is restored to `spBase`!
-/
theorem par_expr_decls_lt_sound {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {fuel : Nat} {root maxDecl : UInt32} {gls : Nat → UInt32} {mem : ByteMem} {st' : ByteState}
    (hsp_ge : 0x3B000000 ≤ (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp_le : (gls Deep.GlobalId.g_sp_b).toNat ≤ 0x3BFFFFF0)
    (hsp_al : (gls Deep.GlobalId.g_sp_b).toNat % 4 = 0)
    (hexpr : MemMatchesExprGraph E mem)
    (hrootSeg0 : root.toNat < 0x015FFFF0)
    (hseg0 : ∀ x y, x.toNat < 0x015FFFF0 → ExprChild E x y → y.toNat < 0x015FFFF0)
    (hcache : CacheValid E mem)
    (hev : byteEvalInstrs env fuel parExprDeclsLtPrefixInstrs
      { locals := initLocals [root, maxDecl], globals := gls, mem := mem, stack := [] } = .ok .ret st')
    (hret1 : st'.stack = [1]) :
    AllDeclsLt E maxDecl root ∧ CacheValid E st'.mem ∧
    st'.globals Deep.GlobalId.g_sp_b = gls Deep.GlobalId.g_sp_b := by
  by_cases hr0 : root = 0
  · subst hr0
    have hdet : byteEvalInstrs env 12 parExprDeclsLtPrefixInstrs
        { locals := initLocals [0, maxDecl], globals := gls, mem := mem, stack := [] } =
        .ok .ret { locals := initLocals [0, maxDecl], globals := gls, mem := mem, stack := [1] } := by
      unfold parExprDeclsLtPrefixInstrs
      simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
        Option.getD_some, beq_self_eq_true, boolToU32_ne_zero, ↓reduceIte]
    obtain ⟨_, rfl⟩ := byteEvalInstrs_det hev hdet
    exact ⟨AllDeclsLt.zero E maxDecl, hcache, rfl⟩
  · have hr0F : (root == 0) = false := beq_eq_false_iff_ne.mpr hr0
    let spBase := gls Deep.GlobalId.g_sp_b
    have hspBaseDef : spBase = gls Deep.GlobalId.g_sp_b := rfl
    rw [← hspBaseDef] at hsp_ge hsp_le hsp_al
    let locs0 := setAt (setAt (setAt (initLocals [root, maxDecl]) 2 spBase)
      9 0xFFFFFFFF) 10 0xFFFFFFFF
    have hpre : byteEvalInstrs env 25 [
        .localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
        .globalGet Deep.GlobalId.g_sp_b, .localSet 2,
        .i32Const 0xFFFFFFFF, .localSet 9,
        .i32Const 0xFFFFFFFF, .localSet 10,
        .localGet 0]
        { locals := initLocals [root, maxDecl], globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := locs0, globals := gls, mem := mem, stack := [root] } := by
      simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, hr0F, boolToU32_ne_zero, locs0, setAt, spBase]
    obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre hev
    obtain ⟨f2, stP, _, hcP, h2⟩ := byteEvalInstrs_call_cons_elim h1
    obtain ⟨_, hlocP, rP, hstkP, hpush⟩ := eval_chk_spb_push_sound H hcP
    have hsEqz : ∀ f, byteEvalInstr env (f + 1) .i32Eqz stP =
        .ok .normal { stP with stack := [boolToU32 (rP == 0)] } := by
      intro f; simp [byteEvalInstr, hstkP]
    obtain ⟨f3, _, h3⟩ := byteEvalInstrs_step hsEqz h2
    rcases byteEvalInstrs_ifEmpty_elim h3 with ⟨hrP0, f4, _, hret0⟩ | ⟨hrPne, f4, _, hblk⟩
    · rcases hret0 with ⟨_, h0 | h0, _⟩ | ⟨_, h0⟩ | ⟨_, hc, _⟩
      · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim' h0; cases hc
      · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim' h0; cases hc
      · obtain ⟨_, hstEq⟩ := byteEvalInstrs_const_ret_elim' h0
        rw [hstEq] at hret1; cases hret1
      · cases hc
    · have hrPNe0 : rP ≠ 0 := by intro h0; subst h0; exact absurd hrPne (by decide)
      obtain ⟨hlt0, hst0, hglP⟩ := hpush hrPNe0
      rw [← hspBaseDef] at hlt0 hst0 hglP
      have hsp1_4 : (spBase + 4).toNat = spBase.toNat + 4 := by
        rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
        rw [h4, Nat.mod_eq_of_lt (by omega)]
      have hinv0 : ParLoopInv E root maxDecl spBase (fun _ => False) { stP with stack := [] } := {
        spBase_ge := hsp_ge
        spBase_al := hsp_al
        spBase_le := by rw [hglP]; simp [setAt]; omega
        sp_le_lim := by rw [hglP]; simp [setAt]; omega
        sp_align := by rw [hglP]; simp [setAt]; omega
        loc_max := by rw [hlocP]; simp [locs0, setAt, initLocals, List.getD]
        loc_spBase := by rw [hlocP]; simp [locs0, setAt]
        loc_nat_d := by rw [hlocP]; intro hne; simp [locs0, setAt] at hne
        loc_str_d := by rw [hlocP]; intro hne; simp [locs0, setAt] at hne
        stk_empty := rfl
        expr_mem := memMatchesExprGraph_of_store_spb hsp_ge hlt0 hst0 hexpr
        seg0_closed := hseg0
        stk_seg0 := by
          rw [hglP]; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          exact onStack_push_seg0 (Nat.le_refl _) hlt0 (by omega) hst0 (fun _ ⟨_, hlo, hhi, _, _⟩ => by omega) hrootSeg0
        cache_inv := cacheInv_of_store_spb hsp_ge hlt0 hst0 hcache.toCacheInv
        root_cov := Or.inr (Or.inl (by
          rw [hglP]; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          exact onStack_push_new (Nat.le_refl _) hlt0 (by omega) hst0))
        s_node := fun _ h => False.elim h
        s_closed := fun _ _ h => False.elim h
      }
      -- Unwrap outer `block $fail` and inner `block $done` and `loop $lp`
      cases f4 with | zero => simp [byteEvalInstrs, byteEvalInstr] at hblk | succ f5 =>
      cases f5 with | zero => simp [byteEvalInstrs, byteEvalInstr] at hblk | succ f6 =>
      cases f6 with | zero => simp [byteEvalInstrs, byteEvalInstr] at hblk | succ f7 =>
      cases f7 with | zero => simp [byteEvalInstrs, byteEvalInstr] at hblk | succ f8 =>
      simp only [byteEvalInstrs, byteEvalInstr] at hblk
      cases hlp : byteEvalInstr env f8 (.loop .empty parExprDeclsLtLoopBody) { stP with stack := [] } with
      | trap _ => simp [hlp] at hblk
      | ok cl stl =>
        simp only [hlp] at hblk
        rcases eval_par_loop_sound H f8 (fun _ => False) { stP with stack := [] } cl stl hinv0 hlp with
          ⟨rfl, hall, hcv, hloc2, hstkL⟩ | rfl
        · -- `cl = .br 0` -> exits `block $done` normally, sets `g_sp_b := spBase`, returns `[1]`!
          cases f8 with | zero => simp [byteEvalInstr] at hblk | succ f9 =>
          cases f9 with | zero => simp [byteEvalInstrs, byteEvalInstr] at hblk | succ f10 =>
          cases f10 with | zero => simp [byteEvalInstrs, byteEvalInstr] at hblk | succ f11 =>
          simp only [byteEvalInstrs, byteEvalInstr, hloc2, hstkL] at hblk
          cases hblk
          exact ⟨hall, hcv, by simp [setAt, spBase]⟩
        · -- `cl = .br 1` -> exits `block $done` as `.br 0` and `block $fail` as `.normal`, NOT `.ret`!
          cases f8 with | zero => simp at hblk | succ _ => simp at hblk

/-- Unconditional O(1) fast-path of `$par_expr_decls_lt` on `root = 0`:
    returns `[1]` with zero memory reads/writes and zero global mutations. -/
theorem par_expr_decls_lt_zero_root (env : ModuleEnv) (maxDecl : UInt32) (gls : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw env 20 (parPrefixBytes ++ [0x0b]) [0, maxDecl] gls mem = some ([1], gls, mem) := by
  unfold byteExecRaw; rw [decode_par_expr_decls_lt_prefix]
  simp only [parExprDeclsLtPrefixInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
    List.getElem?_cons_zero, Option.getD_some, beq_self_eq_true, boolToU32_ne_zero, ↓reduceIte]

-- =============================================================================
-- 8. Wave 20 Track 1 (P0): Full 606-Byte `memory.fill` Decode & `$env_find` Discharge
-- =============================================================================

/-- Exact decoded AST of the 23-byte `$fail` epilogue (`memory.fill` + restore `$g_sp_b` + `0`). -/
def parFailSuffixInstrs : List Instr := [
  .i32Const 0x38400000, .i32Const 0, .i32Const 0x00400000, .memoryFill,
  .localGet 2, .globalSet Deep.GlobalId.g_sp_b, .i32Const 0
]

/-- Full decoded AST of all 606 bytes of `rawBody_par_expr_decls_lt` (including `memory.fill`). -/
def parExprDeclsLtFullInstrs : List Instr :=
  parExprDeclsLtPrefixInstrs ++ parFailSuffixInstrs

set_option maxRecDepth 8192 in
/-- **100% Full 606-byte decoding of `rawBody_par_expr_decls_lt` (including `memory.fill`) by `rfl`!** -/
theorem decode_par_expr_decls_lt_full :
    Decode.decodeBody rawBody_par_expr_decls_lt = some {
      numLocals := 9
      instrs := parExprDeclsLtFullInstrs
    } := by rfl

private theorem byteEvalInstrs_append_split {env : ModuleEnv} :
    ∀ {f : Nat} {is1 is2 : List Instr} {st st' : ByteState} {c : Control},
      byteEvalInstrs env f (is1 ++ is2) st = .ok c st' →
      (c ≠ .normal ∧ byteEvalInstrs env f is1 st = .ok c st') ∨
      (∃ f1 f2 stMid, f1 ≤ f ∧ f2 ≤ f ∧
        byteEvalInstrs env f1 is1 st = .ok .normal stMid ∧
        byteEvalInstrs env f2 is2 stMid = .ok c st')
  | 0, _, _, _, _, _, h => by simp [byteEvalInstrs] at h
  | f + 1, [], is2, st, st', c, h =>
    Or.inr ⟨1, f + 1, st, by omega, Nat.le_refl _, rfl, h⟩
  | f + 1, i :: is1, is2, st, st', c, h => by
    simp only [List.cons_append, byteEvalInstrs] at h
    cases hi : byteEvalInstr env f i st with
    | trap _ => rw [hi] at h; cases h
    | ok c1 st1 =>
      rw [hi] at h
      cases c1 with
      | normal =>
        rcases byteEvalInstrs_append_split h with ⟨hcne, h1⟩ | ⟨f1, f2, stMid, hf1, hf2, h1, h2⟩
        · exact Or.inl ⟨hcne, by simp only [byteEvalInstrs, hi, h1]⟩
        · exact Or.inr ⟨f + 1, f2, stMid, Nat.le_refl _, by omega, by
            simp only [byteEvalInstrs, hi]
            exact Wasm.Hoare.byteEvalInstrs_mono h1 hf1, h2⟩
      | br d =>
        cases h
        exact Or.inl ⟨(fun h => by cases h), by simp only [byteEvalInstrs, hi]⟩
      | ret =>
        cases h
        exact Or.inl ⟨(fun h => by cases h), by simp only [byteEvalInstrs, hi]⟩

private theorem parFailSuffix_returns_zero {env : ModuleEnv} {f : Nat} {st st' : ByteState} {c : Control}
    (h : byteEvalInstrs env f parFailSuffixInstrs st = .ok c st') :
    st'.stack = 0 :: st.stack := by
  unfold parFailSuffixInstrs at h
  cases f with | zero => simp [byteEvalInstrs] at h | succ f1 =>
  cases f1 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f2 =>
  simp only [byteEvalInstrs, byteEvalInstr] at h
  cases f2 with | zero => simp [byteEvalInstr] at h | succ f3 =>
  simp only [byteEvalInstrs, byteEvalInstr] at h
  cases f3 with | zero => simp [byteEvalInstr] at h | succ f4 =>
  simp only [byteEvalInstrs, byteEvalInstr] at h
  cases f4 with | zero => simp [byteEvalInstr] at h | succ f5 =>
  simp only [byteEvalInstrs, byteEvalInstr] at h
  cases hfl : st.mem.fillBytes 0x38400000 0 0x00400000 with
  | none => rw [hfl] at h; cases h
  | some m1 =>
    rw [hfl] at h
    cases f5 with | zero => simp [byteEvalInstr] at h | succ f6 =>
    simp only [byteEvalInstrs, byteEvalInstr] at h
    cases f6 with | zero => simp [byteEvalInstr] at h | succ f7 =>
    simp only [byteEvalInstrs, byteEvalInstr] at h
    cases f7 with | zero => simp [byteEvalInstr] at h | succ f8 =>
    simp only [byteEvalInstrs, byteEvalInstr] at h
    cases h; rfl

/--
  **Full 606-Byte `$par_expr_decls_lt` Soundness (`par_expr_decls_lt_full_sound`)**:
  Directly on `byteExecRaw env fuel rawBody_par_expr_decls_lt [root, maxDecl] gls mem = some ([1], gls', mem')`
  (covering ALL 606 bytes including the `$fail`-path `memory.fill`!).
-/
theorem par_expr_decls_lt_full_sound {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {fuel : Nat} {root maxDecl : UInt32} {gls gls' : Nat → UInt32} {mem mem' : ByteMem}
    (hsp_ge : 0x3B000000 ≤ (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp_le : (gls Deep.GlobalId.g_sp_b).toNat ≤ 0x3BFFFFF0)
    (hsp_al : (gls Deep.GlobalId.g_sp_b).toNat % 4 = 0)
    (hexpr : MemMatchesExprGraph E mem)
    (hrootSeg0 : root.toNat < 0x015FFFF0)
    (hseg0 : ∀ x y, x.toNat < 0x015FFFF0 → ExprChild E x y → y.toNat < 0x015FFFF0)
    (hcache : CacheValid E mem)
    (hExec : byteExecRaw env fuel rawBody_par_expr_decls_lt [root, maxDecl] gls mem = some ([1], gls', mem')) :
    AllDeclsLt E maxDecl root ∧ CacheValid E mem' ∧
    gls' Deep.GlobalId.g_sp_b = gls Deep.GlobalId.g_sp_b := by
  unfold byteExecRaw at hExec
  rw [decode_par_expr_decls_lt_full] at hExec
  dsimp only at hExec
  cases hev : byteEvalInstrs env fuel parExprDeclsLtFullInstrs
      { locals := initLocals [root, maxDecl], globals := gls, mem := mem, stack := [] } with
  | trap _ => rw [hev] at hExec; cases hExec
  | ok c st' =>
    rw [hev] at hExec
    cases c with
    | br _ => cases hExec
    | normal =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hExec
      obtain ⟨hstk, hg', hm'⟩ := hExec
      unfold parExprDeclsLtFullInstrs at hev
      rcases byteEvalInstrs_append_split hev with ⟨hcne, _⟩ | ⟨_, _, stMid, _, _, _, hfail⟩
      · exact absurd rfl hcne
      · have h0 := parFailSuffix_returns_zero hfail
        rw [hstk] at h0; cases h0
    | ret =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hExec
      obtain ⟨hstk, hg', hm'⟩ := hExec
      rw [← hg', ← hm']
      unfold parExprDeclsLtFullInstrs at hev
      rcases byteEvalInstrs_append_split hev with ⟨_, hpre⟩ | ⟨_, _, stMid, _, _, _, hfail⟩
      · exact par_expr_decls_lt_sound H hsp_ge hsp_le hsp_al hexpr hrootSeg0 hseg0 hcache hpre hstk
      · have h0 := parFailSuffix_returns_zero hfail
        rw [hstk] at h0; cases h0

-- =============================================================================
-- 9. Wave 23 Track 4 (P0 Discharge): `$chk_mk_name_u32x2` Real-Bytecode Soundness
--    & `ArenaValid`-Based `seg0_closed` Elimination
-- =============================================================================

/-- **Real-Bytecode Soundness of `$chk_mk_name_u32x2` (`spec_221`, 68 bytes)** over `ByteMem`:
    Directly executes the decoded 68-byte `$chk_mk_name_u32x2` body + 36-byte `$set_error` +
    76-byte `$str_intern` over `ByteMem`, proving that for any `len ≤ 8`,
    `0x3B000000 ≤ gls g_sp_b ≤ 0x3BFFFFF0`, and `gls g_str_ptr ≤ 0x01FFFFF0`:
    - `g_sp_b`, `g_decl_cnt`, and `g_chk_env_mask` are preserved,
    - `ParProtectedAgree (gls g_sp_b) mem st'.mem` holds (Expr Arena Seg 0, Decl Arena,
      Env HT, DAG Cache, and live Work Stack B `[0x3B000000, g_sp_b)` are untouched!),
    - Returns `0` on stack/string OOM or the exact interned `NameId` from `$name_mk_str`. -/
theorem eval_chk_mk_name_u32x2_bytecode_sound {env : ModuleEnv}
    (henv4 : env Generated.Vertical.FuncId.set_error =
      some { numParams := 3, numResults := 0, rawBytes := Generated.Vertical.rawBody_set_error })
    (henv15 : env Generated.Vertical.FuncId.str_intern =
      some { numParams := 2, numResults := 1, rawBytes := Generated.rawBody_str_intern })
    (henv221 : env Deep.FuncId.chk_mk_name_u32x2 = some Generated.All.spec_221)
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem}
    {parent w0 w1 len : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hsp_lo : 0x3B000000 ≤ (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp_hi : (gls Deep.GlobalId.g_sp_b).toNat ≤ 0x3BFFFFF0)
    (hptr_lo : (gls GlobalId.g_str_ptr).toNat ≤ 0x01FFFFF0)
    (hlen : len.toNat ≤ 8)
    (hname : ∀ f l g m p s rs c stN,
      g 1 = gls 1 → g 17 = gls 17 →
      byteEvalInstr env f (.call Generated.Vertical.FuncId.name_mk_str)
        { locals := l, globals := g, mem := m, stack := s :: p :: rs } = .ok c stN →
      c = .normal ∧ stN.locals = l ∧
      stN.globals Deep.GlobalId.g_sp_b = g Deep.GlobalId.g_sp_b ∧
      stN.globals 5 = g 5 ∧ stN.globals 40 = g 40 ∧
      ParProtectedAgree (gls Deep.GlobalId.g_sp_b) m stN.mem ∧
      ∃ r, stN.stack = r :: rs)
    (hcall : byteEvalInstr env fuel (.call Deep.FuncId.chk_mk_name_u32x2)
      { locals := locs, globals := gls, mem := mem, stack := len :: w1 :: w0 :: parent :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧
    st'.globals Deep.GlobalId.g_sp_b = gls Deep.GlobalId.g_sp_b ∧
    st'.globals 5 = gls 5 ∧ st'.globals 40 = gls 40 ∧
    ParProtectedAgree (gls Deep.GlobalId.g_sp_b) mem st'.mem ∧
    ∃ r, st'.stack = r :: rest := by
  obtain ⟨rfl, _, _, _, _, _, cc, resSt, rv, _, henv, hdec, hpop, _, hev, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv221] at henv; cases henv
  rw [decode_chk_mk_name_u32x2] at hdec; cases hdec
  cases hpop
  let buf := gls Deep.GlobalId.g_sp_b
  let locs4 := setAt (initLocals [parent, w0, w1, len]) 4 buf
  have hpre : byteEvalInstrs env 15 [
      .globalGet Deep.GlobalId.g_sp_b, .localSet 4,
      .localGet 4, .i32Const 0x3BFFFFE0, .i32GeU]
      { locals := initLocals [parent, w0, w1, len], globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs4, globals := gls, mem := mem,
                    stack := [boolToU32 (0x3BFFFFE0 ≤ buf)] } := by
    simp [byteEvalInstrs, byteEvalInstr, locs4, setAt, buf]
  obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre hev
  have hbody : resSt.globals Deep.GlobalId.g_sp_b = buf ∧
      resSt.globals 5 = gls 5 ∧ resSt.globals 40 = gls 40 ∧
      ParProtectedAgree buf mem resSt.mem ∧ ∃ r, resSt.stack = [r] := by
    rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨_, _, _, hoom⟩ | ⟨hnotOom, _, _, hok⟩
    · have hoom_pre : byteEvalInstrs env 10 [.i32Const 13, .localGet 4, .i32Const 0]
          { locals := locs4, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [0, buf, 13] } := by
        simp [byteEvalInstrs, byteEvalInstr, locs4, setAt]
      have hoomRun : ∀ {f' c' s'},
          byteEvalInstrs env f' [.i32Const 13, .localGet 4, .i32Const 0,
            .call Generated.Vertical.FuncId.set_error, .i32Const 0, .ret]
            { locals := locs4, globals := gls, mem := mem, stack := [] } = .ok c' s' →
          c' = .ret ∧ s'.globals = gls ∧ ParProtectedAgree buf mem s'.mem ∧ s'.stack = [0] := by
        intro f' c' s' h
        obtain ⟨_, _, ha⟩ := byteEvalInstrs_det_prefix hoom_pre h
        obtain ⟨_, stE, _, hcE, hb⟩ := byteEvalInstrs_call_cons_elim ha
        obtain ⟨_, _, hgE, hsE, hpag⟩ := eval_set_error_par_protected henv4 (Nat.le_trans hsp_hi (by decide)) hcE
        have hret0 : byteEvalInstrs env 6 [.i32Const 0, .ret] stE =
            .ok .ret { stE with stack := [0] } := by
          rcases stE with ⟨l, g, m, s⟩; dsimp only at hsE; subst hsE; rfl
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hb hret0
        exact ⟨rfl, hgE, hpag, rfl⟩
      rcases hoom with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
      · obtain ⟨hc, _⟩ := hoomRun hbr; cases hc
      · obtain ⟨hc, _⟩ := hoomRun hbr; cases hc
      · obtain ⟨_, hg, hpag, hstk⟩ := hoomRun hbr
        exact ⟨by rw [hg], by rw [hg], by rw [hg], hpag, 0, hstk⟩
      · obtain ⟨hc, _⟩ := hoomRun hbr; cases hc
    · have hbuf_lt : buf.toNat < 0x3BFFFFE0 := by
        cases Nat.lt_or_ge buf.toNat 0x3BFFFFE0 with
        | inl hlt => exact hlt
        | inr hge =>
          have hle : (0x3BFFFFE0 : UInt32) ≤ buf := by
            rw [UInt32.le_iff_toNat_le]; exact hge
          simp [hle, boolToU32] at hnotOom
      have hpreS0 : byteEvalInstrs env 10 [.localGet 4, .localGet 1]
          { locals := locs4, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [w0, buf] } := by
        simp [byteEvalInstrs, byteEvalInstr, locs4, setAt, initLocals, List.getD]
      obtain ⟨_, _, hs0⟩ := byteEvalInstrs_det_prefix hpreS0 hok
      cases hst0 : mem.store32 buf w0 with
      | none => exact False.elim (byteEvalInstrs_store32_none_absurd (eff_add_zero buf) hst0 hs0)
      | some m1 =>
        have hpreS1 : byteEvalInstrs env 14 [.i32Store 2 0, .localGet 4, .localGet 2]
            { locals := locs4, globals := gls, mem := mem, stack := [w0, buf] } =
            .ok .normal { locals := locs4, globals := gls, mem := m1, stack := [w1, buf] } := by
          simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hst0, locs4, setAt, initLocals, List.getD]
        obtain ⟨_, _, hs1⟩ := byteEvalInstrs_det_prefix hpreS1 hs0
        have heff4 : effectiveAddr buf 4 = some (buf + 4) := by
          unfold effectiveAddr
          have h4 : (4 : UInt32).toNat = 4 := rfl
          rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
          congr 1; apply u32_eq_of_toNat_eq
          simp only [UInt32.toNat_add, UInt32.toNat_ofNat]
          omega
        cases hst1 : m1.store32 (buf + 4) w1 with
        | none => exact False.elim (byteEvalInstrs_store32_none_absurd heff4 hst1 hs1)
        | some m2 =>
          have hpreI : byteEvalInstrs env 14 [.i32Store 2 4, .localGet 4, .localGet 3]
              { locals := locs4, globals := gls, mem := m1, stack := [w1, buf] } =
              .ok .normal { locals := locs4, globals := gls, mem := m2, stack := [len, buf] } := by
            simp [byteEvalInstrs, byteEvalInstr, heff4, hst1, locs4, setAt, initLocals, List.getD]
          obtain ⟨_, _, hs2⟩ := byteEvalInstrs_det_prefix hpreI hs1
          obtain ⟨_, stS, _, hcS, hs3⟩ := byteEvalInstrs_call_cons_elim hs2
          obtain ⟨_, hlS, hgS, hpagS, strOff, hstkS⟩ :=
            eval_str_intern_par_protected henv4 henv15 (sp := buf) (by omega) hptr_lo hlen hcS
          have hbuf4 : (buf + 4).toNat = buf.toNat + 4 := by
            rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
            rw [h4, Nat.mod_eq_of_lt (by omega)]
          have hbuf_lo : 0x3B000000 ≤ buf.toNat := hsp_lo
          have hbuf_hi : buf.toNat ≤ 0x3BFFFFF0 := hsp_hi
          have hpag01 : ParProtectedAgree buf mem m2 :=
            (parProtectedAgree_of_store32_above_sp hbuf_lo hbuf_hi (Nat.le_refl _) (by omega) hst0).trans
              (parProtectedAgree_of_store32_above_sp hbuf_lo hbuf_hi (by omega) (by omega) hst1)
          have hpag2 : ParProtectedAgree buf mem stS.mem := hpag01.trans hpagS
          let locs5 := setAt locs4 5 strOff
          have hpreEqz : byteEvalInstrs env 10 [.localSet 5, .localGet 5, .i32Eqz] stS =
              .ok .normal { stS with locals := locs5, stack := [boolToU32 (strOff == 0)] } := by
            rcases stS with ⟨l, g, m, s⟩; dsimp only at hlS hstkS; subst hlS; subst hstkS
            simp [byteEvalInstrs, byteEvalInstr, locs5, setAt]
          obtain ⟨_, _, hs4⟩ := byteEvalInstrs_det_prefix hpreEqz hs3
          rcases byteEvalInstrs_ifEmpty_elim hs4 with ⟨_, _, _, hs0ret⟩ | ⟨_, _, _, hsOk⟩
          · have hdet0 : byteEvalInstrs env 6 [.i32Const 0, .ret]
                { stS with locals := locs5, stack := [] } =
                .ok .ret { stS with locals := locs5, stack := [0] } := rfl
            rcases hs0ret with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
            · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
            · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
            · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hbr hdet0
              exact ⟨hgS Deep.GlobalId.g_sp_b (by decide), hgS 5 (by decide), hgS 40 (by decide), hpag2, 0, rfl⟩
            · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
          · have hpreN : byteEvalInstrs env 10 [.localGet 0, .localGet 5]
                { stS with locals := locs5, stack := [] } =
                .ok .normal { stS with locals := locs5, stack := [strOff, parent] } := by
              simp [byteEvalInstrs, byteEvalInstr, locs5, locs4, setAt, initLocals, List.getD]
            obtain ⟨_, _, hs5⟩ := byteEvalInstrs_det_prefix hpreN hsOk
            obtain ⟨_, stN, _, hcN, hs6⟩ := byteEvalInstrs_call_cons_elim hs5
            obtain ⟨_, _, hgNsp, hgN5, hgN40, hpagN, rN, hstkN⟩ :=
              hname _ locs5 stS.globals stS.mem parent strOff [] .normal stN
                (hgS 1 (by decide)) (hgS 17 (by decide)) hcN
            have hnil : byteEvalInstrs env 2 [] stN = .ok .normal stN := rfl
            obtain ⟨_, rfl⟩ := byteEvalInstrs_det hs6 hnil
            exact ⟨by rw [hgNsp, hgS Deep.GlobalId.g_sp_b (by decide)],
                   by rw [hgN5, hgS 5 (by decide)],
                   by rw [hgN40, hgS 40 (by decide)],
                   hpag2.trans hpagN, rN, hstkN⟩
  obtain ⟨hgsp, hg5, hg40, hpag, r, hr⟩ := hbody
  rw [hr] at htake
  dsimp only [Generated.All.spec_221, takeResults] at htake
  cases htake
  rw [hstEq]
  exact ⟨rfl, rfl, hgsp, hg5, hg40, hpag, r, rfl⟩

/-- **ArenaValid-Backed Full 606-Byte `$par_expr_decls_lt` Soundness (`par_expr_decls_lt_arenaValid_sound`)**:
    Eliminates both `MemMatchesExprGraph` and `seg0_closed` directly from `Proofs.VerticalCore.ArenaValid`
    whenever all Expr Seg-0 nodes in the DAG are `av.exprValid`. -/
theorem par_expr_decls_lt_arenaValid_sound {env : ModuleEnv}
    {fuel : Nat} {root maxDecl natName strName : UInt32}
    {gls gls' : Nat → UInt32} {mem mem' : ByteMem}
    {envV : Spec.VEnv} {lctx : Spec.VLctx}
    (av : Proofs.VerticalCore.ArenaValid mem gls envV lctx)
    (H : ParEnv env (exprGraphOfMem mem gls natName strName))
    (hsp_ge : 0x3B000000 ≤ (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp_le : (gls Deep.GlobalId.g_sp_b).toNat ≤ 0x3BFFFFF0)
    (hsp_al : (gls Deep.GlobalId.g_sp_b).toNat % 4 = 0)
    (hrootValid : av.exprValid root)
    (hallValid : ∀ x, x.toNat < Proofs.VerticalCore.exprMaxEntries → x ≠ 0 →
      (exprGraphOfMem mem gls natName strName).tag x ≠ 0 → av.exprValid x)
    (hunalloc : ∀ x, Proofs.VerticalCore.exprMaxEntries ≤ x.toNat → x.toNat < 0x015FFFF0 →
      (exprGraphOfMem mem gls natName strName).tag x = 0)
    (hcache : CacheValid (exprGraphOfMem mem gls natName strName) mem)
    (hExec : byteExecRaw env fuel rawBody_par_expr_decls_lt [root, maxDecl] gls mem = some ([1], gls', mem')) :
    AllDeclsLt (exprGraphOfMem mem gls natName strName) maxDecl root ∧
    CacheValid (exprGraphOfMem mem gls natName strName) mem' ∧
    gls' Deep.GlobalId.g_sp_b = gls Deep.GlobalId.g_sp_b := by
  have hm := memMatchesExprGraph_ofMem mem gls natName strName
  have hseg0 : ∀ x y, x.toNat < 0x015FFFF0 →
      ExprChild (exprGraphOfMem mem gls natName strName) x y → y.toNat < 0x015FFFF0 := by
    intro x y hx hch
    have htagNe0 : (exprGraphOfMem mem gls natName strName).tag x ≠ 0 := by
      rcases hch.2 with ⟨h, _⟩ | ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        (rw [h]; decide)
    by_cases hlt : x.toNat < Proofs.VerticalCore.exprMaxEntries
    · exact (seg0_closed_of_arenaValid av _ hm x y (hallValid x hlt hch.1 htagNe0) hch).2
    · exact absurd (hunalloc x (Nat.le_of_not_lt hlt) hx) htagNe0
  exact par_expr_decls_lt_full_sound H hsp_ge hsp_le hsp_al hm
    (Nat.lt_trans (av.expr_valid_lt root hrootValid) (by decide)) hseg0 hcache hExec

-- =============================================================================
-- 10. Wave 24 Track 2 (P0 Closure): Zero-Callee-Hypothesis Discharge on
--     `Generated.All.allKernelEnv` + `ArenaValid`
-- =============================================================================

set_option maxRecDepth 8192 in
/-- **Zero-Callee-Hypothesis Soundness of `$chk_mk_name_u32x2` on `Generated.All.allKernelEnv`**:
    Discharges the `hname` hypothesis of `eval_chk_mk_name_u32x2_bytecode_sound` directly against
    the real extracted Wasm32 bytecode of `$chk_mk_name_u32x2` (`spec_221`), `$str_intern` (`spec_15`),
    `$name_mk_str` (`spec_26`), `$rehash_name_ht` (`spec_25`), `$rehash_ht` (`spec_24`),
    `$hash_mix` (`spec_20`), `$str_hash` (`spec_22`), `$str_eq` (`spec_23`), and `$set_error` (`spec_4`)
    in `Generated.All.allKernelEnv`. Establishes `ParProtectedAgree (gls g_sp_b) mem st'.mem`
    and preservation of `g_sp_b`, `g_decl_cnt`, and `g_chk_env_mask` with ZERO abstract callees! -/
theorem eval_chk_mk_name_u32x2_allKernel_sound
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem}
    {parent w0 w1 len : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hsp_lo : 0x3B000000 ≤ (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp_hi : (gls Deep.GlobalId.g_sp_b).toNat ≤ 0x3BFFFFF0)
    (hptr_lo : (gls GlobalId.g_str_ptr).toNat ≤ 0x01FFFFF0)
    (hcnt : ValidNameCnt (gls 1))
    (hmask : (gls 17).toNat ≤ 0x3FFFFF)
    (hlen : len.toNat ≤ 8)
    (hcall : byteEvalInstr Generated.All.allKernelEnv fuel (.call Deep.FuncId.chk_mk_name_u32x2)
      ⟨locs, gls, mem, len :: w1 :: w0 :: parent :: rest⟩ = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧
    st'.globals Deep.GlobalId.g_sp_b = gls Deep.GlobalId.g_sp_b ∧
    st'.globals 5 = gls 5 ∧ st'.globals 40 = gls 40 ∧
    ParProtectedAgree (gls Deep.GlobalId.g_sp_b) mem st'.mem ∧
    ∃ r, st'.stack = r :: rest := by
  refine eval_chk_mk_name_u32x2_bytecode_sound rfl rfl rfl hsp_lo hsp_hi hptr_lo hlen ?_ hcall
  intro f l g m p s rs c stN hg1 hg17 hcN
  obtain ⟨rfl, hl, hg, _, _, hpag, _, r, hr⟩ :=
    eval_name_mk_str_par_protected rfl rfl rfl rfl rfl rfl rfl
      (sp := gls Deep.GlobalId.g_sp_b) (by omega) (by rw [hg1]; exact hcnt) (by rw [hg17]; exact hmask) hcN
  exact ⟨rfl, hl, hg Deep.GlobalId.g_sp_b (by decide) (by decide),
    hg 5 (by decide) (by decide), hg 40 (by decide) (by decide), hpag, r, hr⟩

set_option maxRecDepth 8192 in
/-- **Zero-Callee-Hypothesis Soundness of `$env_find` on `Generated.All.allKernelEnv` + `ArenaValid`**:
    Discharges all 3 bytecode bindings (`chk_decl_addr`, `chk_name_hash`, `env_find`) by `rfl`
    and `gls 40 < 0xFFFFFFFF` directly from `av.env_mask_bound`. -/
theorem eval_env_find_allKernel_sound
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem} {nm : UInt32}
    {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    {envV : Spec.VEnv} {lctx : Spec.VLctx}
    (av : Proofs.VerticalCore.ArenaValid mem gls envV lctx)
    (hgInit : 1 < (gls 5).toNat ∨ gls 40 = 0xFFFF)
    (hcall : byteEvalInstr Generated.All.allKernelEnv fuel (.call Deep.FuncId.env_find)
      ⟨locs, gls, mem, nm :: rest⟩ = .ok ctrl st') :
    ctrl = .normal ∧ st' = ⟨locs, gls, mem, parEnvFindMem gls mem nm :: rest⟩ :=
  eval_env_find_bytecode_sound rfl rfl rfl hgInit
    (Nat.lt_of_le_of_lt av.env_mask_bound (by decide)) hcall

end Proofs.ParAcyclicity
