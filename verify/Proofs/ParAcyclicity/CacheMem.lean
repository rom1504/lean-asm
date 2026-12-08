import Proofs.ParAcyclicity.Spec

namespace Proofs.ParAcyclicity

open Wasm Kernel Generated Generated.Deep Proofs.LevelOrder

-- =============================================================================
-- 3. Cache & Work Stack B Region Arithmetic and Memory Separation
-- =============================================================================

/-- Monotonic DAG cache address for expression ID `e`:
    `0x38400000 + (((e * 0x9E3779B1) & 0x7FFFF) << 3)` in `[0x38400000 .. 0x387FFFF8]`. -/
def parCacheAddr (e : UInt32) : UInt32 :=
  (0x38400000 : UInt32) + (((e * 0x9E3779B1) &&& 0x7FFFF) <<< (3 &&& 31))

theorem parCacheAddr_bounds (e : UInt32) :
    0x38400000 ≤ (parCacheAddr e).toNat ∧
    (parCacheAddr e).toNat + 8 ≤ 0x38800000 ∧
    (parCacheAddr e).toNat % 8 = 0 := by
  unfold parCacheAddr
  have hsh3 : ((3 : UInt32) &&& 31).toNat % 32 = 3 := by decide
  have hmask : ((e * 0x9E3779B1) &&& 0x7FFFF).toNat ≤ 0x7FFFF := by
    have h1 := UInt32.toNat_and (e * 0x9E3779B1) 0x7FFFF
    have h2 : (0x7FFFF : UInt32).toNat = 0x7FFFF := by decide
    rw [h1, h2]
    exact Nat.and_le_right
  have hsl : (((e * 0x9E3779B1) &&& 0x7FFFF) <<< (3 &&& 31)).toNat =
      ((e * 0x9E3779B1) &&& 0x7FFFF).toNat * 8 := by
    rw [UInt32.toNat_shiftLeft, hsh3, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hbase : (0x38400000 : UInt32).toNat = 0x38400000 := by decide
  have hadd : ((0x38400000 : UInt32) + (((e * 0x9E3779B1) &&& 0x7FFFF) <<< (3 &&& 31))).toNat =
      0x38400000 + ((e * 0x9E3779B1) &&& 0x7FFFF).toNat * 8 := by
    rw [UInt32.toNat_add, hbase, hsl, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Cache word `+4` address is `parCacheAddr e + 4` with no 32-bit wrap and disjoint from Work Stack B. -/
theorem parCacheAddr_add4_toNat (e : UInt32) :
    (parCacheAddr e + 4).toNat = (parCacheAddr e).toNat + 4 := by
  have ⟨_, hhi, _⟩ := parCacheAddr_bounds e
  rw [UInt32.toNat_add]
  have h4 : (4 : UInt32).toNat = 4 := rfl
  rw [h4, Nat.mod_eq_of_lt (by omega)]

/-- Cache slots are completely disjoint from Work Stack B `[0x3B000000 .. 0x3C000000)`. -/
theorem parCacheAddr_ne_spb (e a : UInt32) (ha : 0x3B000000 ≤ a.toNat) :
    a ≠ parCacheAddr e ∧ a ≠ parCacheAddr e + 4 := by
  have ⟨_, hhi, _⟩ := parCacheAddr_bounds e
  have h4 := parCacheAddr_add4_toNat e
  constructor
  · intro heq; subst heq; omega
  · intro heq; subst heq; omega

/-- Distinct 8-byte cache slots never alias: `parCacheAddr e ≠ parCacheAddr e' + 4` always! -/
theorem parCacheAddr_ne_add4 (e e' : UInt32) : parCacheAddr e ≠ parCacheAddr e' + 4 := by
  have ⟨_, _, hmod1⟩ := parCacheAddr_bounds e
  have ⟨_, _, hmod2⟩ := parCacheAddr_bounds e'
  have h4 := parCacheAddr_add4_toNat e'
  intro heq
  have := congrArg UInt32.toNat heq
  omega

/-- Membership in Work Stack B segment `[spBase, sp)`. -/
def OnStack (spBase sp : UInt32) (mem : ByteMem) (e : UInt32) : Prop :=
  ∃ a : UInt32, spBase.toNat ≤ a.toNat ∧ a.toNat < sp.toNat ∧
    (a.toNat - spBase.toNat) % 4 = 0 ∧ mem.read32 a = e

/-- Soundness of the monotonic DAG cache `[0x38400000 .. 0x387FFFF8]` relative to
    an in-flight closed set `S` (initially `fun _ => False`). -/
def CacheInv (E : ExprGraph) (maxDecl : UInt32) (S : UInt32 → Prop) (mem : ByteMem) : Prop :=
  ∀ e : UInt32, mem.read32 (parCacheAddr e) = e → e ≠ 0 →
    AllDeclsLt E (mem.read32 (parCacheAddr e + 4)) e ∨
    (mem.read32 (parCacheAddr e + 4) = maxDecl ∧ S e)

/-- Global cache soundness predicate (between calls to `$par_expr_decls_lt`):
    every cached `(e, m)` entry with `e ≠ 0` genuinely satisfies `AllDeclsLt E m e`. -/
def CacheValid (E : ExprGraph) (mem : ByteMem) : Prop :=
  ∀ e : UInt32, mem.read32 (parCacheAddr e) = e → e ≠ 0 →
    AllDeclsLt E (mem.read32 (parCacheAddr e + 4)) e

theorem CacheValid.toCacheInv {E : ExprGraph} {maxDecl : UInt32} {mem : ByteMem}
    (h : CacheValid E mem) : CacheInv E maxDecl (fun _ => False) mem :=
  fun e he hne => Or.inl (h e he hne)

theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h

/-- Writing `(e, maxDecl)` into `parCacheAddr e` preserves `CacheInv` when extending `S` with `e`. -/
theorem cacheInv_write_pair {E : ExprGraph} {maxDecl e : UInt32} {S : UInt32 → Prop}
    {mem mem1 mem2 : ByteMem}
    (hinv : CacheInv E maxDecl S mem)
    (hs1 : mem.store32 (parCacheAddr e) e = some mem1)
    (hs2 : mem1.store32 (parCacheAddr e + 4) maxDecl = some mem2) :
    CacheInv E maxDecl (fun z => S z ∨ z = e) mem2 := by
  have ⟨heLo, heHi, heMod⟩ := parCacheAddr_bounds e
  have he4 := parCacheAddr_add4_toNat e
  intro x hx hne
  have ⟨hxLo, hxHi, hxMod⟩ := parCacheAddr_bounds x
  have hx4 := parCacheAddr_add4_toNat x
  have hdisj_x_e4 : (parCacheAddr e + 4).toNat + 4 ≤ (parCacheAddr x).toNat ∨
      (parCacheAddr x).toNat + 4 ≤ (parCacheAddr e + 4).toNat := by omega
  have hr_x : mem2.read32 (parCacheAddr x) = mem1.read32 (parCacheAddr x) :=
    ByteMem.read32_store32_disjoint hs2 (by omega) (by omega) hdisj_x_e4
  rw [hr_x] at hx
  by_cases hslot : parCacheAddr x = parCacheAddr e
  · rw [hslot] at hx
    rw [ByteMem.read32_store32_same hs1 (by omega)] at hx
    rw [hslot, ByteMem.read32_store32_same hs2 (by omega)]
    exact Or.inr ⟨rfl, Or.inr hx.symm⟩
  · have hneNat : (parCacheAddr x).toNat ≠ (parCacheAddr e).toNat :=
      fun h => hslot (u32_eq_of_toNat_eq h)
    have hdisj_x_e : (parCacheAddr e).toNat + 4 ≤ (parCacheAddr x).toNat ∨
        (parCacheAddr x).toNat + 4 ≤ (parCacheAddr e).toNat := by omega
    have hdisj_x4_e4 : (parCacheAddr e + 4).toNat + 4 ≤ (parCacheAddr x + 4).toNat ∨
        (parCacheAddr x + 4).toNat + 4 ≤ (parCacheAddr e + 4).toNat := by omega
    have hdisj_x4_e : (parCacheAddr e).toNat + 4 ≤ (parCacheAddr x + 4).toNat ∨
        (parCacheAddr x + 4).toNat + 4 ≤ (parCacheAddr e).toNat := by omega
    rw [ByteMem.read32_store32_disjoint hs1 (by omega) (by omega) hdisj_x_e] at hx
    rw [ByteMem.read32_store32_disjoint hs2 (by omega) (by omega) hdisj_x4_e4]
    rw [ByteMem.read32_store32_disjoint hs1 (by omega) (by omega) hdisj_x4_e]
    rcases hinv x hx hne with hall | ⟨hm, hSx⟩
    · exact Or.inl hall
    · exact Or.inr ⟨hm, Or.inl hSx⟩

-- =============================================================================
-- 4. Environment Contract & Exact Bytecode Verification of `$chk_spb_push`
-- =============================================================================

/-- Two memories agree on Expr Arena Seg 0 `[0x06800000..0x32800000)`,
    the DAG cache `[0x38400000..0x38800000)`, and Work Stack B `[0x3B000000..0x3C000000)`. -/
def MemAgreeCacheAndStack (m1 m2 : ByteMem) : Prop :=
  ∀ a : UInt32, ((0x06800000 ≤ a.toNat ∧ a.toNat < 0x32800000) ∨
                 (0x38400000 ≤ a.toNat ∧ a.toNat < 0x38800000) ∨
                 (0x3B000000 ≤ a.toNat ∧ a.toNat < 0x3C000000)) →
    m1.read32 a = m2.read32 a

/-- `mem` faithfully stores `ExprGraph E` in Expr Arena Seg 0 (`[0x06800000..0x327FFFF0)`,
    `e.toNat < 0x015FFFF0`, 32 bytes per node). -/
def MemMatchesExprGraph (E : ExprGraph) (mem : ByteMem) : Prop :=
  ∀ e : UInt32, e.toNat < 0x015FFFF0 →
    let eoff : UInt32 := e <<< (5 &&& 31)
    mem.read32 ((0x06800000 : UInt32) + eoff) = E.tag e ∧
    mem.read32 ((0x06800004 : UInt32) + eoff) = E.a e ∧
    mem.read32 ((0x06800008 : UInt32) + eoff) = E.b e ∧
    mem.read32 ((0x0680000C : UInt32) + eoff) = E.c e ∧
    mem.read32 ((0x06800010 : UInt32) + eoff) = E.d e

/-- Arithmetic bounds for Expr Arena Seg 0 field addresses `base + (e <<< 5)`. -/
theorem exprSeg0_addr_bounds {e base : UInt32}
    (he : e.toNat < 0x015FFFF0)
    (hlo : 0x06800000 ≤ base.toNat) (hhi : base.toNat ≤ 0x06800010) :
    (e <<< (5 &&& 31)).toNat = e.toNat * 32 ∧
    base.toNat + (e <<< (5 &&& 31)).toNat < 2 ^ 32 ∧
    (base + (e <<< (5 &&& 31))).toNat = base.toNat + e.toNat * 32 ∧
    0x06800000 ≤ (base + (e <<< (5 &&& 31))).toNat ∧
    (base + (e <<< (5 &&& 31))).toNat + 4 ≤ 0x32800000 := by
  have hsh5 : ((5 : UInt32) &&& 31).toNat % 32 = 5 := by decide
  have heoff : (e <<< (5 &&& 31)).toNat = e.toNat * 32 := by
    rw [UInt32.toNat_shiftLeft, hsh5, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hadd : (base + (e <<< (5 &&& 31))).toNat = base.toNat + e.toNat * 32 := by
    rw [UInt32.toNat_add, heoff, Nat.mod_eq_of_lt (by omega)]
  exact ⟨heoff, by omega, hadd, by omega, by omega⟩

/--
  Module environment contract for `$par_expr_decls_lt`:
  - Uses the EXACT raw Wasm32 bytecode of `$chk_spb_push`, `$chk_expr_a`, `$chk_expr_c`
    (and `$par_expr_decls_lt`, which inlines `tag/a/b/c/d` loads for tags 0..7).
  - ALL 5 `h_expr_tag/a/b/c/d` callee hypotheses are DISCHARGED directly against `ByteMem`
    and `rawBody_chk_expr_a` / `rawBody_chk_expr_c`!
  - Only `$env_find` and `$chk_mk_name_u32x2` remain as explicitly tracked callee contracts
    (see `verify/OBLIGATIONS.md`).
-/
structure ParEnv (env : ModuleEnv) (E : ExprGraph) : Prop where
  h_spb_push : env Deep.FuncId.chk_spb_push =
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_spb_push }
  h_chk_expr_a : env Deep.FuncId.chk_expr_a =
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a }
  h_chk_expr_c : env Deep.FuncId.chk_expr_c =
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_c }
  h_env_find : ∀ fuel locs gls mem nm rest ctrl st',
    byteEvalInstr env fuel (.call Deep.FuncId.env_find)
      { locals := locs, globals := gls, mem := mem, stack := nm :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st' = { locals := locs, globals := gls, mem := mem, stack := E.envFind nm :: rest }
  h_mk_name_nat : ∀ fuel locs gls mem rest ctrl st',
    byteEvalInstr env fuel (.call Deep.FuncId.chk_mk_name_u32x2)
      { locals := locs, globals := gls, mem := mem, stack := 3 :: 0 :: 0x0074614E :: 0 :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st'.locals = locs ∧ st'.stack = E.natName :: rest ∧
    st'.globals Deep.GlobalId.g_sp_b = gls Deep.GlobalId.g_sp_b ∧
    MemAgreeCacheAndStack mem st'.mem
  h_mk_name_str : ∀ fuel locs gls mem rest ctrl st',
    byteEvalInstr env fuel (.call Deep.FuncId.chk_mk_name_u32x2)
      { locals := locs, globals := gls, mem := mem, stack := 6 :: 0x0000676E :: 0x69727453 :: 0 :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st'.locals = locs ∧ st'.stack = E.strName :: rest ∧
    st'.globals Deep.GlobalId.g_sp_b = gls Deep.GlobalId.g_sp_b ∧
    MemAgreeCacheAndStack mem st'.mem


theorem ParEnv.eval_chk_expr_a {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem} {e : UInt32} {rest : List UInt32}
    {ctrl : Control} {st' : ByteState}
    (hm : MemMatchesExprGraph E mem) (he : e.toNat < 0x015FFFF0)
    (hcall : byteEvalInstr env fuel (.call Deep.FuncId.chk_expr_a)
      { locals := locs, globals := gls, mem := mem, stack := e :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st' = { locals := locs, globals := gls, mem := mem, stack := E.a e :: rest } := by
  cases fuel with
  | zero => simp [byteEvalInstr] at hcall
  | succ f =>
    simp only [byteEvalInstr, H.h_chk_expr_a, decode_chk_expr_a, popArgs, List.nil_append] at hcall
    have hld_body : ∀ {cb stb},
        byteEvalInstrs env f [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
          { locals := initLocals [e], globals := gls, mem := mem, stack := [] } = .ok cb stb →
        cb = .normal ∧ stb = { locals := initLocals [e], globals := gls, mem := mem, stack := [E.a e] } := by
      intro cb stb h
      have hpre : byteEvalInstrs env 10 [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add]
          { locals := initLocals [e], globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := initLocals [e], globals := gls, mem := mem,
                        stack := [(0x06800004 : UInt32) + (e <<< (5 &&& 31))] } := rfl
      obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre h
      cases hld : mem.load32 ((0x06800004 : UInt32) + (e <<< (5 &&& 31))) with
      | none =>
        exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero _) hld h1)
      | some v =>
        have hv : v = E.a e := by
          unfold ByteMem.load32 at hld; split at hld <;> cases hld
          exact (hm e he).2.1
        have hdet : byteEvalInstrs env 5 [.i32Load 2 0]
            { locals := initLocals [e], globals := gls, mem := mem,
              stack := [(0x06800004 : UInt32) + (e <<< (5 &&& 31))] } =
            .ok .normal { locals := initLocals [e], globals := gls, mem := mem, stack := [E.a e] } := by
          simp only [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld, hv]
        exact byteEvalInstrs_det h1 hdet
    cases hb : byteEvalInstrs env f [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
        { locals := initLocals [e], globals := gls, mem := mem, stack := [] } with
    | trap _ => simp [hb] at hcall
    | ok cb stb =>
      obtain ⟨rfl, rfl⟩ := hld_body hb
      simp only [hb, takeResults, List.cons_append, List.nil_append, ByteEvalResult.ok.injEq] at hcall
      exact ⟨hcall.1.symm, hcall.2.symm⟩

/-- Discharged call-site soundness for `$chk_expr_c` directly from its 16-byte raw Wasm bytecode! -/
theorem ParEnv.eval_chk_expr_c {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem} {e : UInt32} {rest : List UInt32}
    {ctrl : Control} {st' : ByteState}
    (hm : MemMatchesExprGraph E mem) (he : e.toNat < 0x015FFFF0)
    (hcall : byteEvalInstr env fuel (.call Deep.FuncId.chk_expr_c)
      { locals := locs, globals := gls, mem := mem, stack := e :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st' = { locals := locs, globals := gls, mem := mem, stack := E.c e :: rest } := by
  cases fuel with
  | zero => simp [byteEvalInstr] at hcall
  | succ f =>
    simp only [byteEvalInstr, H.h_chk_expr_c, decode_chk_expr_c, popArgs, List.nil_append] at hcall
    have hld_body : ∀ {cb stb},
        byteEvalInstrs env f [.i32Const 0x0680000C, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
          { locals := initLocals [e], globals := gls, mem := mem, stack := [] } = .ok cb stb →
        cb = .normal ∧ stb = { locals := initLocals [e], globals := gls, mem := mem, stack := [E.c e] } := by
      intro cb stb h
      have hpre : byteEvalInstrs env 10 [.i32Const 0x0680000C, .localGet 0, .i32Const 5, .i32Shl, .i32Add]
          { locals := initLocals [e], globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := initLocals [e], globals := gls, mem := mem,
                        stack := [(0x0680000C : UInt32) + (e <<< (5 &&& 31))] } := rfl
      obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre h
      cases hld : mem.load32 ((0x0680000C : UInt32) + (e <<< (5 &&& 31))) with
      | none =>
        exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero _) hld h1)
      | some v =>
        have hv : v = E.c e := by
          unfold ByteMem.load32 at hld; split at hld <;> cases hld
          exact (hm e he).2.2.2.1
        have hdet : byteEvalInstrs env 5 [.i32Load 2 0]
            { locals := initLocals [e], globals := gls, mem := mem,
              stack := [(0x0680000C : UInt32) + (e <<< (5 &&& 31))] } =
            .ok .normal { locals := initLocals [e], globals := gls, mem := mem, stack := [E.c e] } := by
          simp only [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld, hv]
        exact byteEvalInstrs_det h1 hdet
    cases hb : byteEvalInstrs env f [.i32Const 0x0680000C, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
        { locals := initLocals [e], globals := gls, mem := mem, stack := [] } with
    | trap _ => simp [hb] at hcall
    | ok cb stb =>
      obtain ⟨rfl, rfl⟩ := hld_body hb
      simp only [hb, takeResults, List.cons_append, List.nil_append, ByteEvalResult.ok.injEq] at hcall
      exact ⟨hcall.1.symm, hcall.2.symm⟩

theorem memMatchesExprGraph_of_store_spb {E : ExprGraph} {sp v : UInt32} {mem mem' : ByteMem}
    (hsp : 0x3B000000 ≤ sp.toNat) (hspLim : sp.toNat < 0x3BFFFFF0)
    (hst : mem.store32 sp v = some mem') (hm : MemMatchesExprGraph E mem) :
    MemMatchesExprGraph E mem' := by
  intro e he
  have hb0 := exprSeg0_addr_bounds he (base := 0x06800000) (by decide) (by decide)
  have hb4 := exprSeg0_addr_bounds he (base := 0x06800004) (by decide) (by decide)
  have hb8 := exprSeg0_addr_bounds he (base := 0x06800008) (by decide) (by decide)
  have hbC := exprSeg0_addr_bounds he (base := 0x0680000C) (by decide) (by decide)
  have hb10 := exprSeg0_addr_bounds he (base := 0x06800010) (by decide) (by decide)
  obtain ⟨ht, ha, hb, hc, hd⟩ := hm e he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ByteMem.read32_store32_disjoint hst (by omega) (by omega) (by omega)]; exact ht
  · rw [ByteMem.read32_store32_disjoint hst (by omega) (by omega) (by omega)]; exact ha
  · rw [ByteMem.read32_store32_disjoint hst (by omega) (by omega) (by omega)]; exact hb
  · rw [ByteMem.read32_store32_disjoint hst (by omega) (by omega) (by omega)]; exact hc
  · rw [ByteMem.read32_store32_disjoint hst (by omega) (by omega) (by omega)]; exact hd

theorem memMatchesExprGraph_of_store_cache {E : ExprGraph} {x v1 v2 : UInt32}
    {mem mem1 mem2 : ByteMem}
    (hs1 : mem.store32 (parCacheAddr x) v1 = some mem1)
    (hs2 : mem1.store32 (parCacheAddr x + 4) v2 = some mem2)
    (hm : MemMatchesExprGraph E mem) :
    MemMatchesExprGraph E mem2 := by
  have ⟨hxLo, hxHi, _⟩ := parCacheAddr_bounds x
  have hx4 := parCacheAddr_add4_toNat x
  intro e he
  have hb0 := exprSeg0_addr_bounds he (base := 0x06800000) (by decide) (by decide)
  have hb4 := exprSeg0_addr_bounds he (base := 0x06800004) (by decide) (by decide)
  have hb8 := exprSeg0_addr_bounds he (base := 0x06800008) (by decide) (by decide)
  have hbC := exprSeg0_addr_bounds he (base := 0x0680000C) (by decide) (by decide)
  have hb10 := exprSeg0_addr_bounds he (base := 0x06800010) (by decide) (by decide)
  obtain ⟨ht, ha, hb, hc, hd⟩ := hm e he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ByteMem.read32_store32_disjoint hs2 (by omega) (by omega) (by omega),
        ByteMem.read32_store32_disjoint hs1 (by omega) (by omega) (by omega)]; exact ht
  · rw [ByteMem.read32_store32_disjoint hs2 (by omega) (by omega) (by omega),
        ByteMem.read32_store32_disjoint hs1 (by omega) (by omega) (by omega)]; exact ha
  · rw [ByteMem.read32_store32_disjoint hs2 (by omega) (by omega) (by omega),
        ByteMem.read32_store32_disjoint hs1 (by omega) (by omega) (by omega)]; exact hb
  · rw [ByteMem.read32_store32_disjoint hs2 (by omega) (by omega) (by omega),
        ByteMem.read32_store32_disjoint hs1 (by omega) (by omega) (by omega)]; exact hc
  · rw [ByteMem.read32_store32_disjoint hs2 (by omega) (by omega) (by omega),
        ByteMem.read32_store32_disjoint hs1 (by omega) (by omega) (by omega)]; exact hd

theorem memMatchesExprGraph_of_memAgree {E : ExprGraph} {m1 m2 : ByteMem}
    (hag : MemAgreeCacheAndStack m1 m2) (hm : MemMatchesExprGraph E m1) :
    MemMatchesExprGraph E m2 := by
  intro e he
  have hb0 := exprSeg0_addr_bounds he (base := 0x06800000) (by decide) (by decide)
  have hb4 := exprSeg0_addr_bounds he (base := 0x06800004) (by decide) (by decide)
  have hb8 := exprSeg0_addr_bounds he (base := 0x06800008) (by decide) (by decide)
  have hbC := exprSeg0_addr_bounds he (base := 0x0680000C) (by decide) (by decide)
  have hb10 := exprSeg0_addr_bounds he (base := 0x06800010) (by decide) (by decide)
  obtain ⟨ht, ha, hb, hc, hd⟩ := hm e he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hag _ (Or.inl ⟨hb0.2.2.2.1, by omega⟩)]; exact ht
  · rw [← hag _ (Or.inl ⟨hb4.2.2.2.1, by omega⟩)]; exact ha
  · rw [← hag _ (Or.inl ⟨hb8.2.2.2.1, by omega⟩)]; exact hb
  · rw [← hag _ (Or.inl ⟨hbC.2.2.2.1, by omega⟩)]; exact hc
  · rw [← hag _ (Or.inl ⟨hb10.2.2.2.1, by omega⟩)]; exact hd

theorem byteEvalInstrs_const_ret_elim' {env : ModuleEnv} {fuel : Nat} {v : UInt32} {st : ByteState}
    {ctrl : Control} {st' : ByteState}
    (h : byteEvalInstrs env fuel [.i32Const v, .ret] st = .ok ctrl st') :
    ctrl = .ret ∧ st' = { st with stack := v :: st.stack } := by
  have h1 : ∀ f, byteEvalInstr env (f + 1) (.i32Const v) st = .ok .normal { st with stack := v :: st.stack } :=
    fun _ => rfl
  obtain ⟨f, _, h2⟩ := byteEvalInstrs_step h1 h
  cases f with
  | zero => simp [byteEvalInstrs, byteEvalInstr] at h2
  | succ _ => simp [byteEvalInstrs, byteEvalInstr] at h2; exact ⟨h2.1.symm, h2.2.symm⟩

/-- Arbitrary-fuel soundness of the real `$chk_spb_push` Wasm32 bytecode (47 bytes):
    when it returns `r ≠ 0`, `r = 1`, `sp < 0x3BFFFFF0`, `mem.store32 sp v = some st'.mem`,
    and `$g_sp_b` is incremented by 4. -/
theorem eval_chk_spb_push_sound {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem} {v : UInt32} {rest : List UInt32}
    {ctrl : Control} {st' : ByteState}
    (h : byteEvalInstr env fuel (.call Deep.FuncId.chk_spb_push)
      { locals := locs, globals := gls, mem := mem, stack := v :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ r : UInt32, st'.stack = r :: rest ∧
      (r ≠ 0 →
        (gls Deep.GlobalId.g_sp_b).toNat < 0x3BFFFFF0 ∧
        mem.store32 (gls Deep.GlobalId.g_sp_b) v = some st'.mem ∧
        st'.globals = setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b + 4)) := by
  obtain ⟨rfl, f, spec, body, args, callerStack, ctrlC, resSt, retVals,
    _, henv, hdec, hpop, hctrlC, hev, htake, rfl⟩ := byteEvalInstr_call_elim h
  rw [H.h_spb_push] at henv; cases henv
  rw [decode_chk_spb_push] at hdec; cases hdec
  simp only [popArgs, List.nil_append] at hpop; cases hpop
  let sp := gls Deep.GlobalId.g_sp_b
  let locs1 := setAt (initLocals [v]) 1 sp
  have hpre : byteEvalInstrs env 12 [.globalGet Deep.GlobalId.g_sp_b, .localSet 1, .localGet 1, .i32Const 0x3BFFFFF0, .i32GeU]
      { locals := initLocals [v], globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs1, globals := gls, mem := mem, stack := [boolToU32 (0x3BFFFFF0 ≤ sp)] } := by
    simp [byteEvalInstrs, byteEvalInstr, locs1, setAt, sp]
  obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre hev
  rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨hovf, f2, _, hthen⟩ | ⟨hnof, f2, _, helse⟩
  · -- Overflow branch: calls `$set_error` and returns `[0]`
    have hpreErr : byteEvalInstrs env 10 [.i32Const 13, .localGet 1, .i32Const 0]
        { locals := locs1, globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := locs1, globals := gls, mem := mem, stack := [0, sp, 13] } := by
      simp [byteEvalInstrs, byteEvalInstr, locs1, setAt]
    have hretZero : ∀ {cb stb},
        byteEvalInstrs env f2 [.i32Const 13, .localGet 1, .i32Const 0, .call Generated.FuncId.set_error, .i32Const 0, .ret]
          { locals := locs1, globals := gls, mem := mem, stack := [] } = .ok cb stb →
        cb = .ret ∧ takeResults 1 stb.stack = some [0] := by
      intro cb stb hb
      obtain ⟨f3, _, h3⟩ := byteEvalInstrs_det_prefix hpreErr hb
      obtain ⟨f4, stE, _, _, h4⟩ := byteEvalInstrs_call_cons_elim h3
      obtain ⟨rfl, rfl⟩ := byteEvalInstrs_const_ret_elim' h4
      exact ⟨rfl, rfl⟩
    rcases hthen with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨_, rfl, hb⟩
    · obtain ⟨hc, _⟩ := hretZero hb; cases hc
    · obtain ⟨hc, _⟩ := hretZero hb; cases hc
    · obtain ⟨_, htk0⟩ := hretZero hb
      rw [htk0] at htake; simp only [Option.some.injEq] at htake; subst htake
      exact ⟨rfl, rfl, 0, rfl, fun hne => absurd rfl hne⟩
    · obtain ⟨hc, _⟩ := hretZero hb; cases hc
  · -- Success branch: `sp < 0x3BFFFFF0`, stores `v` at `sp`, bumps `$g_sp_b`, returns `[1]`
    have hlt : sp.toNat < 0x3BFFFFF0 := by
      have hfalse : decide ((0x3BFFFFF0 : UInt32) ≤ sp) = false := by
        cases hdec : decide ((0x3BFFFFF0 : UInt32) ≤ sp)
        · rfl
        · rw [hdec] at hnof; cases hnof
      have hnotle : ¬((0x3BFFFFF0 : UInt32) ≤ sp) := of_decide_eq_false hfalse
      have h3b : (0x3BFFFFF0 : UInt32).toNat = 0x3BFFFFF0 := by decide
      have : ¬(0x3BFFFFF0 ≤ sp.toNat) := fun hle => hnotle (UInt32.le_iff_toNat_le.mpr (by omega))
      omega
    cases hst : mem.store32 sp v with
    | none =>
      have heff : effectiveAddr sp 0 = some sp := by
        unfold effectiveAddr
        have hlt32 : sp.toNat < 2 ^ 32 := sp.toBitVec.isLt
        have h0 : (0 : UInt32).toNat = 0 := rfl
        simp [h0, hlt32]
      have htrap : ∀ f, byteEvalInstrs env f [.localGet 1, .localGet 0, .i32Store 2 0,
          .localGet 1, .i32Const 4, .i32Add, .globalSet Deep.GlobalId.g_sp_b, .i32Const 1]
          { locals := locs1, globals := gls, mem := mem, stack := [] } ≠ .ok ctrlC resSt := by
        intro f hf
        cases f with | zero => simp [byteEvalInstrs] at hf | succ f1 =>
        cases f1 with | zero => simp [byteEvalInstrs, byteEvalInstr] at hf | succ f2 =>
        cases f2 with | zero => simp [byteEvalInstrs, byteEvalInstr] at hf | succ f3 =>
        cases f3 with | zero => simp [byteEvalInstrs, byteEvalInstr] at hf | succ f4 =>
        simp [byteEvalInstrs, byteEvalInstr, locs1, setAt, initLocals, List.getD, heff, hst] at hf
      exact absurd helse (htrap _)
    | some mem' =>
      have heff : effectiveAddr sp 0 = some sp := by
        unfold effectiveAddr
        have hlt32 : sp.toNat < 2 ^ 32 := sp.toBitVec.isLt
        have h0 : (0 : UInt32).toNat = 0 := rfl
        simp [h0, hlt32]
      have hdet : byteEvalInstrs env 20 [.localGet 1, .localGet 0, .i32Store 2 0,
          .localGet 1, .i32Const 4, .i32Add, .globalSet Deep.GlobalId.g_sp_b, .i32Const 1]
          { locals := locs1, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs1, globals := setAt gls Deep.GlobalId.g_sp_b (sp + 4),
                        mem := mem', stack := [1] } := by
        simp [byteEvalInstrs, byteEvalInstr, locs1, setAt, initLocals, List.getD, heff, hst]
      obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det helse hdet
      simp only [takeResults, Option.some.injEq] at htake; subst htake
      exact ⟨rfl, rfl, 1, rfl, fun _ => ⟨hlt, rfl, rfl⟩⟩


end Proofs.ParAcyclicity
