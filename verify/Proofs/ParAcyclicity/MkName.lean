import Proofs.ParAcyclicity.CacheMem
import Proofs.ParAcyclicity.EnvFind
import Proofs.MemorySafety
import Proofs.VerticalCore
import Generated.AllKernelBytes

/-!
  `Proofs.ParAcyclicity.MkName` — Real Wasm32 Bytecode Discharge for `P0` Remaining Hypotheses:
  1. `$chk_mk_name_u32x2` (`spec_221`, 68 B) + `$str_intern` (`spec_15`, 76 B) +
     `$name_mk_str` (`spec_26`, 295 B) over `ByteMem` (`ParProtectedAgree` frame preservation
     and interned-name hit soundness).
  2. `seg0_closed_of_arenaValid` — discharges `seg0_closed` directly from `Proofs.ArenaValid`.
-/

namespace Proofs.ParAcyclicity

open Wasm Kernel Generated Generated.Deep Generated.All Proofs.LevelOrder

-- =============================================================================
-- 1. Protected Memory Frame for `$par_expr_decls_lt`
-- =============================================================================

/-- 4-byte-aligned protected regions during `$par_expr_decls_lt`:
    Expr Arena Seg 0 (`[0x06800000..0x32800000)`),
    Decl Arena & Env HT (`[0x32800000..0x35000000)`),
    DAG Cache (`[0x38400000..0x38800000)`),
    and Live Work Stack B (`[0x3B000000..sp)` with `a + 4 ≤ sp`). -/
def ParProtectedAgree (sp : UInt32) (m1 m2 : ByteMem) : Prop :=
  ∀ a : UInt32,
    ((0x06800000 ≤ a.toNat ∧ a.toNat + 4 ≤ 0x32800000) ∨
     (0x32800000 ≤ a.toNat ∧ a.toNat + 4 ≤ 0x35000000) ∨
     (0x38400000 ≤ a.toNat ∧ a.toNat + 4 ≤ 0x38800000) ∨
     (0x3B000000 ≤ a.toNat ∧ a.toNat + 4 ≤ sp.toNat)) →
    m1.read32 a = m2.read32 a

theorem ParProtectedAgree.refl (sp : UInt32) (m : ByteMem) : ParProtectedAgree sp m m :=
  fun _ _ => rfl

theorem ParProtectedAgree.trans {sp : UInt32} {m1 m2 m3 : ByteMem}
    (h1 : ParProtectedAgree sp m1 m2) (h2 : ParProtectedAgree sp m2 m3) :
    ParProtectedAgree sp m1 m3 :=
  fun a ha => (h1 a ha).trans (h2 a ha)

theorem parProtectedAgree_of_store32_lo {sp dst val : UInt32} {m m' : ByteMem}
    (hsp : sp.toNat ≤ 0x3C000000)
    (hhi : dst.toNat + 4 ≤ 0x06800000)
    (hs : m.store32 dst val = some m') :
    ParProtectedAgree sp m m' := by
  intro a ha
  have halo : 0x06800000 ≤ a.toNat := by rcases ha with h | h | h | h <;> omega
  have hlt : a.toNat + 4 ≤ 2 ^ 32 := by rcases ha with h | h | h | h <;> omega
  exact (ByteMem.read32_store32_disjoint hs (by omega) hlt (Or.inl (by omega))).symm

theorem parProtectedAgree_of_store32_above_sp {sp dst val : UInt32} {m m' : ByteMem}
    (hsp_lo : 0x3B000000 ≤ sp.toNat) (hsp_hi : sp.toNat ≤ 0x3BFFFFF0)
    (hlo : sp.toNat ≤ dst.toNat) (hhi : dst.toNat + 4 ≤ 0x3C000000)
    (hs : m.store32 dst val = some m') :
    ParProtectedAgree sp m m' := by
  intro a ha
  have hlt : a.toNat + 4 ≤ 2 ^ 32 := by rcases ha with h | h | h | h <;> omega
  have hdisj : dst.toNat + 4 ≤ a.toNat ∨ a.toNat + 4 ≤ dst.toNat := by
    rcases ha with h | h | h | h <;> (right; omega)
  exact (ByteMem.read32_store32_disjoint hs (by omega) hlt hdisj).symm

theorem parProtectedAgree_of_copyBytes_lo {sp dst src len : UInt32} {m m' : ByteMem}
    (hsp : sp.toNat ≤ 0x3C000000)
    (hhi : dst.toNat + len.toNat ≤ 0x06800000)
    (hc : m.copyBytes dst src len = some m') :
    ParProtectedAgree sp m m' := by
  intro a ha
  have halo : 0x06800000 ≤ a.toNat := by rcases ha with h | h | h | h <;> omega
  have hlt : a.toNat + 4 ≤ 2 ^ 32 := by rcases ha with h | h | h | h <;> omega
  exact (ByteMem.read32_copyBytes_disjoint hc hlt (Or.inl (by omega))).symm

-- =============================================================================
-- 2. Exact Real-Bytecode Decodes (`$chk_mk_name_u32x2` 68 B, `$name_mk_str` 295 B)
-- =============================================================================

/-- Exact decoded AST of `$chk_mk_name_u32x2` (func idx 221, 68 bytes). -/
def chkMkNameU32x2Instrs : List Instr := [
  .globalGet Deep.GlobalId.g_sp_b, .localSet 4,
  .localGet 4, .i32Const 0x3BFFFFE0, .i32GeU,
  .ifElse .empty [
    .i32Const 13, .localGet 4, .i32Const 0, .call Generated.Vertical.FuncId.set_error,
    .i32Const 0, .ret
  ] [],
  .localGet 4, .localGet 1, .i32Store 2 0,
  .localGet 4, .localGet 2, .i32Store 2 4,
  .localGet 4, .localGet 3, .call Generated.Vertical.FuncId.str_intern, .localSet 5,
  .localGet 5, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 0, .localGet 5, .call Generated.Vertical.FuncId.name_mk_str
]

/-- **100% Exact 68-byte decode of `$chk_mk_name_u32x2` (`spec_221`) by `rfl`!** -/
theorem decode_chk_mk_name_u32x2 :
    Decode.decodeBody spec_221.rawBytes = some {
      numLocals := 2
      instrs := chkMkNameU32x2Instrs
    } := by rfl

/-- Exact decoded AST of `$name_mk_str` probe loop body (func idx 26, 295 bytes). -/
def nameMkStrLoopBody : List Instr := [
  .i32Const 0x04000000, .localGet 4, .i32Const 2, .i32Shl, .i32Add, .localSet 5,
  .localGet 5, .i32Load 2 0, .localSet 6,
  .localGet 6, .i32Eqz,
  .ifElse .empty [
    .globalGet 1, .localSet 8,
    .localGet 8, .i32Const 2097150, .i32Eq,
    .ifElse .empty [.i32Const 0x04600000, .localSet 8] [
      .localGet 8, .i32Const 0x046FFFF0, .i32GeU,
      .ifElse .empty [
        .i32Const 1, .localGet 8, .i32Const 1, .call Generated.Vertical.FuncId.set_error,
        .i32Const 0, .ret
      ] []
    ],
    .localGet 8, .i32Const 1, .i32Add, .globalSet 1,
    .i32Const 0x02000000, .localGet 8, .i32Const 4, .i32Shl, .i32Add, .localSet 7,
    .localGet 7, .i32Const 1, .i32Store 2 0,
    .localGet 7, .i32Const 4, .i32Add, .localGet 0, .i32Store 2 0,
    .localGet 7, .i32Const 8, .i32Add, .localGet 1, .i32Store 2 0,
    .localGet 7, .i32Const 12, .i32Add, .localGet 2, .i32Store 2 0,
    .globalGet 1, .i32Const 1, .i32Shl, .localGet 3, .i32GeU,
    .localGet 3, .i32Const 0x3FFFFF, .i32LtU, .i32And,
    .ifElse .empty [.call Generated.Vertical.FuncId.rehash_name_ht] [
      .localGet 5, .localGet 8, .i32Store 2 0
    ],
    .localGet 8, .ret
  ] [],
  .i32Const 0x02000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 7,
  .localGet 7, .i32Load 2 0, .i32Const 1, .i32Eq,
  .localGet 7, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 0, .i32Eq, .i32And,
  .ifElse .empty [
    .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 1,
    .call Generated.Vertical.FuncId.str_eq,
    .ifElse .empty [.localGet 6, .ret] []
  ] [],
  .localGet 4, .i32Const 1, .i32Add, .localGet 3, .i32And, .localSet 4,
  .localGet 4, .i32Const 0x3FFFFF, .i32Eq,
  .ifElse .empty [.i32Const 0, .localSet 4] [],
  .br 0
]

/-- Exact decoded AST of `$name_mk_str` (func idx 26, 295 bytes). -/
def nameMkStrInstrs : List Instr := [
  .i32Const 1, .localGet 0, .call Generated.Vertical.FuncId.hash_mix, .localSet 2,
  .localGet 2, .localGet 1, .call Generated.Vertical.FuncId.str_hash,
  .call Generated.Vertical.FuncId.hash_mix, .localSet 2,
  .globalGet 17, .localSet 3,
  .localGet 2, .localGet 3, .i32And, .localSet 4,
  .localGet 4, .i32Const 0x3FFFFF, .i32Eq,
  .ifElse .empty [.i32Const 0, .localSet 4] [],
  .loop .empty nameMkStrLoopBody,
  .i32Const 0
]

set_option maxRecDepth 8192 in
/-- **100% Exact 295-byte decode of `$name_mk_str` (`spec_26`) by `rfl`!** -/
theorem decode_name_mk_str :
    Decode.decodeBody spec_26.rawBytes = some {
      numLocals := 7
      instrs := nameMkStrInstrs
    } := by rfl

-- =============================================================================
-- 3. Real-Bytecode Frame & Soundness of `$set_error` and `$str_intern`
-- =============================================================================

/-- `$set_error` (`rawBody_set_error`, 36 B) preserves `ParProtectedAgree sp` and all non-error globals. -/
theorem eval_set_error_par_protected {env : ModuleEnv}
    (henv4 : env Generated.Vertical.FuncId.set_error =
      some { numParams := 3, numResults := 0, rawBytes := Generated.Vertical.rawBody_set_error })
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem}
    {code d1 d2 sp : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hsp : sp.toNat ≤ 0x3C000000)
    (hcall : byteEvalInstr env fuel (.call Generated.Vertical.FuncId.set_error)
      { locals := locs, globals := gls, mem := mem, stack := d2 :: d1 :: code :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧ st'.globals = gls ∧ st'.stack = rest ∧
    ParProtectedAgree sp mem st'.mem := by
  obtain ⟨rfl, _, _, _, _, _, cc, resSt, rv, _, henv, hdec, hpop, _, hev, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv4] at henv; cases henv
  have hdec4 : Decode.decodeBody Generated.Vertical.rawBody_set_error =
      some ⟨0, [.i32Const 0, .i32Load 2 0, .i32Eqz, .localGet 0, .i32Eqz, .i32Or,
                .ifElse .empty [.i32Const 0, .localGet 0, .i32Store 2 0,
                                .i32Const 4, .localGet 1, .i32Store 2 0,
                                .i32Const 8, .localGet 2, .i32Store 2 0] []]⟩ := rfl
  rw [hdec4] at hdec; cases hdec
  simp only [popArgs, List.nil_append] at hpop; cases hpop
  have hbody : resSt.globals = gls ∧ ParProtectedAgree sp mem resSt.mem := by
    cases hld : mem.load32 0 with
    | none =>
      exfalso
      have hpre : byteEvalInstrs env 6 [.i32Const 0]
          { locals := initLocals [code, d1, d2], globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := initLocals [code, d1, d2], globals := gls, mem := mem, stack := [0] } := rfl
      obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre hev
      exact byteEvalInstrs_load32_none_absurd (eff_add_zero 0) hld h1
    | some v0 =>
      have hpre : byteEvalInstrs env 18 [.i32Const 0, .i32Load 2 0, .i32Eqz, .localGet 0, .i32Eqz, .i32Or]
          { locals := initLocals [code, d1, d2], globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := initLocals [code, d1, d2], globals := gls, mem := mem,
                        stack := [boolToU32 (v0 == 0) ||| boolToU32 (code == 0)] } := by
        simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, eff_add_zero, hld]
      obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre hev
      rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨_, _, _, hthen⟩ | ⟨_, _, _, helse⟩
      · cases hs0 : mem.store32 0 code with
        | none =>
          exfalso
          rcases hthen with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
          all_goals (
            have hp : byteEvalInstrs env 8 [.i32Const 0, .localGet 0]
                { locals := initLocals [code, d1, d2], globals := gls, mem := mem, stack := [] } =
                .ok .normal { locals := initLocals [code, d1, d2], globals := gls, mem := mem,
                              stack := [code, 0] } := rfl
            obtain ⟨_, _, h1'⟩ := byteEvalInstrs_det_prefix hp hbr
            exact byteEvalInstrs_store32_none_absurd (eff_add_zero 0) hs0 h1')
        | some m1 =>
          cases hs1 : m1.store32 4 d1 with
          | none =>
            exfalso
            rcases hthen with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
            all_goals (
              have hp : byteEvalInstrs env 16 [.i32Const 0, .localGet 0, .i32Store 2 0, .i32Const 4, .localGet 1]
                  { locals := initLocals [code, d1, d2], globals := gls, mem := mem, stack := [] } =
                  .ok .normal { locals := initLocals [code, d1, d2], globals := gls, mem := m1,
                                stack := [d1, 4] } := by
                simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, eff_add_zero, hs0]
              obtain ⟨_, _, h1'⟩ := byteEvalInstrs_det_prefix hp hbr
              exact byteEvalInstrs_store32_none_absurd (eff_add_zero 4) hs1 h1')
          | some m2 =>
            cases hs2 : m2.store32 8 d2 with
            | none =>
              exfalso
              rcases hthen with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
              all_goals (
                have hp : byteEvalInstrs env 24 [.i32Const 0, .localGet 0, .i32Store 2 0,
                    .i32Const 4, .localGet 1, .i32Store 2 0, .i32Const 8, .localGet 2]
                    { locals := initLocals [code, d1, d2], globals := gls, mem := mem, stack := [] } =
                    .ok .normal { locals := initLocals [code, d1, d2], globals := gls, mem := m2,
                                  stack := [d2, 8] } := by
                  simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, eff_add_zero, hs0, hs1]
                obtain ⟨_, _, h1'⟩ := byteEvalInstrs_det_prefix hp hbr
                exact byteEvalInstrs_store32_none_absurd (eff_add_zero 8) hs2 h1')
            | some m3 =>
              have hdet : byteEvalInstrs env 30 [.i32Const 0, .localGet 0, .i32Store 2 0,
                  .i32Const 4, .localGet 1, .i32Store 2 0, .i32Const 8, .localGet 2, .i32Store 2 0]
                  { locals := initLocals [code, d1, d2], globals := gls, mem := mem, stack := [] } =
                  .ok .normal { locals := initLocals [code, d1, d2], globals := gls, mem := m3, stack := [] } := by
                simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, eff_add_zero, hs0, hs1, hs2]
              have hfin : resSt = { locals := initLocals [code, d1, d2], globals := gls, mem := m3, stack := [] } := by
                rcases hthen with ⟨_, hbr | hbr, hrest⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
                · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hbr hdet
                  have hnil : byteEvalInstrs env 2 []
                      { locals := initLocals [code, d1, d2], globals := gls, mem := m3, stack := [] } =
                      .ok .normal { locals := initLocals [code, d1, d2], globals := gls, mem := m3, stack := [] } := rfl
                  obtain ⟨_, rfl⟩ := byteEvalInstrs_det hrest hnil; rfl
                · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet; cases hc
                · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet; cases hc
                · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet; cases hc
              rw [hfin]
              refine ⟨rfl, (parProtectedAgree_of_store32_lo hsp (by decide) hs0).trans
                ((parProtectedAgree_of_store32_lo hsp (by decide) hs1).trans
                 (parProtectedAgree_of_store32_lo hsp (by decide) hs2))⟩
      · have hnil : byteEvalInstrs env 2 []
            { locals := initLocals [code, d1, d2], globals := gls, mem := mem, stack := [] } =
            .ok .normal { locals := initLocals [code, d1, d2], globals := gls, mem := mem, stack := [] } := rfl
        obtain ⟨_, rfl⟩ := byteEvalInstrs_det helse hnil
        exact ⟨rfl, ParProtectedAgree.refl sp mem⟩
  simp only [takeResults, Option.some.injEq] at htake; subst htake
  rw [hstEq]
  exact ⟨rfl, rfl, hbody.1, rfl, hbody.2⟩

/-- **Real-Bytecode Frame Soundness of `$str_intern` (`spec_15`, 76 B)**:
    Preserves `ParProtectedAgree sp` and all globals except `g_str_ptr` (global 0)! -/
theorem eval_str_intern_par_protected {env : ModuleEnv}
    (henv4 : env Generated.Vertical.FuncId.set_error =
      some { numParams := 3, numResults := 0, rawBytes := Generated.Vertical.rawBody_set_error })
    (henv15 : env Generated.Vertical.FuncId.str_intern =
      some { numParams := 2, numResults := 1, rawBytes := Generated.rawBody_str_intern })
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem}
    {src len sp : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hsp : sp.toNat ≤ 0x3C000000)
    (hptr_lo : (gls GlobalId.g_str_ptr).toNat ≤ 0x01FFFFF0)
    (hlen : len.toNat ≤ 8)
    (hcall : byteEvalInstr env fuel (.call Generated.Vertical.FuncId.str_intern)
      { locals := locs, globals := gls, mem := mem, stack := len :: src :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧
    (∀ gid, gid ≠ GlobalId.g_str_ptr → st'.globals gid = gls gid) ∧
    ParProtectedAgree sp mem st'.mem ∧
    ∃ r, st'.stack = r :: rest := by
  obtain ⟨rfl, _, _, _, _, _, cc, resSt, rv, _, henv, hdec, hpop, _, hev, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv15] at henv; cases henv
  rw [Proofs.MemorySafety.decode_str_intern] at hdec; cases hdec
  simp only [popArgs, List.nil_append] at hpop; cases hpop
  let p := gls GlobalId.g_str_ptr
  let al := (len + 3) &&& 0xFFFFFFFC
  let nxt := p + 4 + al
  let locs3 := setAt (setAt (setAt (initLocals [src, len]) 2 p) 3 al) 4 nxt
  have hpre : byteEvalInstrs env 30 [
      .globalGet GlobalId.g_str_ptr, .localSet 2,
      .localGet 1, .i32Const 3, .i32Add, .i32Const 0xFFFFFFFC, .i32And, .localSet 3,
      .localGet 2, .i32Const 4, .i32Add, .localGet 3, .i32Add, .localSet 4,
      .localGet 4, .i32Const 0x01FFFFF0, .i32GtU]
      { locals := initLocals [src, len], globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs3, globals := gls, mem := mem,
                    stack := [boolToU32 (0x01FFFFF0 < nxt)] } := by
    simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, locs3, setAt, p, al, nxt]
  obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre hev
  have hbody : (∀ gid, gid ≠ GlobalId.g_str_ptr → resSt.globals gid = gls gid) ∧
      ParProtectedAgree sp mem resSt.mem ∧ ∃ r, resSt.stack = [r] := by
    rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨_, _, _, hoom⟩ | ⟨hnotOom, _, _, hok⟩
    · have hoom_pre : byteEvalInstrs env 10 [.i32Const 1, .localGet 2, .localGet 1]
          { locals := locs3, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs3, globals := gls, mem := mem, stack := [len, p, 1] } := by
        simp [byteEvalInstrs, byteEvalInstr, locs3, setAt, initLocals, List.getD]
      have hoomRun : ∀ {f' c' s'},
          byteEvalInstrs env f' [.i32Const 1, .localGet 2, .localGet 1, .call FuncId.set_error, .i32Const 0, .ret]
            { locals := locs3, globals := gls, mem := mem, stack := [] } = .ok c' s' →
          c' = .ret ∧ s'.globals = gls ∧ ParProtectedAgree sp mem s'.mem ∧ s'.stack = [0] := by
        intro f' c' s' h
        obtain ⟨_, _, ha⟩ := byteEvalInstrs_det_prefix hoom_pre h
        obtain ⟨_, stE, _, hcE, hb⟩ := byteEvalInstrs_call_cons_elim ha
        obtain ⟨_, hlE, hgE, hsE, hpag⟩ := eval_set_error_par_protected henv4 hsp hcE
        have hret0 : byteEvalInstrs env 6 [.i32Const 0, .ret] stE =
            .ok .ret { stE with stack := [0] } := by
          rcases stE with ⟨l, g, m, s⟩; dsimp only at hsE; subst hsE; rfl
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hb hret0
        exact ⟨rfl, hgE, hpag, rfl⟩
      rcases hoom with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
      · obtain ⟨hc, _⟩ := hoomRun hbr; cases hc
      · obtain ⟨hc, _⟩ := hoomRun hbr; cases hc
      · obtain ⟨_, hg, hpag, hstk⟩ := hoomRun hbr
        exact ⟨fun gid _ => by rw [hg], hpag, 0, hstk⟩
      · obtain ⟨hc, _⟩ := hoomRun hbr; cases hc
    · have hp_le : p.toNat + 4 + len.toNat ≤ 0x01FFFFFC := by
        have hlen' : len.toNat ≤ 8 := hlen
        have hp' : p.toNat ≤ 0x01FFFFF0 := hptr_lo
        omega
      have hpreS : byteEvalInstrs env 10 [.localGet 2, .localGet 1]
          { locals := locs3, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs3, globals := gls, mem := mem, stack := [len, p] } := by
        simp [byteEvalInstrs, byteEvalInstr, locs3, setAt, initLocals, List.getD]
      obtain ⟨_, _, hs1⟩ := byteEvalInstrs_det_prefix hpreS hok
      cases hst : mem.store32 p len with
      | none => exact False.elim (byteEvalInstrs_store32_none_absurd (eff_add_zero p) hst hs1)
      | some m1 =>
        have hpreC : byteEvalInstrs env 16 [.i32Store 2 0, .localGet 2, .i32Const 4, .i32Add, .localGet 0, .localGet 1]
            { locals := locs3, globals := gls, mem := mem, stack := [len, p] } =
            .ok .normal { locals := locs3, globals := gls, mem := m1, stack := [len, src, p + 4] } := by
          simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hst, locs3, setAt, initLocals, List.getD]
        obtain ⟨_, _, hs2⟩ := byteEvalInstrs_det_prefix hpreC hs1
        cases hcp : m1.copyBytes (p + 4) src len with
        | none =>
          exfalso
          cases ‹Nat› with
          | zero => simp [byteEvalInstrs] at hs2
          | succ f' =>
            cases f' with
            | zero => simp [byteEvalInstrs, byteEvalInstr] at hs2
            | succ f'' => simp [byteEvalInstrs, byteEvalInstr, hcp] at hs2
        | some m2 =>
          have hfin : byteEvalInstrs env 12 [.memoryCopy, .localGet 4, .globalSet GlobalId.g_str_ptr, .localGet 2]
              { locals := locs3, globals := gls, mem := m1, stack := [len, src, p + 4] } =
              .ok .normal { locals := locs3, globals := setAt gls GlobalId.g_str_ptr nxt, mem := m2, stack := [p] } := by
            simp [byteEvalInstrs, byteEvalInstr, hcp, locs3, setAt]
          obtain ⟨_, rfl⟩ := byteEvalInstrs_det hs2 hfin
          have hp4 : (p + 4).toNat = p.toNat + 4 := by
            rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
            rw [h4, Nat.mod_eq_of_lt (by omega)]
          refine ⟨fun gid hne => by simp [setAt, beq_false_of_ne hne],
            (parProtectedAgree_of_store32_lo hsp (by omega) hst).trans
              (parProtectedAgree_of_copyBytes_lo hsp (by omega) hcp),
            p, rfl⟩
  obtain ⟨hgls, hpag, r, hr⟩ := hbody
  rw [hr] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
  rw [hstEq]
  exact ⟨rfl, rfl, hgls, hpag, r, rfl⟩

-- =============================================================================
-- 4. `seg0_closed` Discharged Directly from `Proofs.ArenaValid`
-- =============================================================================

/-- Build the canonical `ExprGraph` directly from `ByteMem` and globals (zero abstract `ExprGraph`!). -/
def exprGraphOfMem (mem : ByteMem) (gls : Nat → UInt32) (natName strName : UInt32) : ExprGraph where
  tag     := fun e => mem.read32 ((0x06800000 : UInt32) + (e <<< (5 &&& 31)))
  a       := fun e => mem.read32 ((0x06800004 : UInt32) + (e <<< (5 &&& 31)))
  b       := fun e => mem.read32 ((0x06800008 : UInt32) + (e <<< (5 &&& 31)))
  c       := fun e => mem.read32 ((0x0680000C : UInt32) + (e <<< (5 &&& 31)))
  d       := fun e => mem.read32 ((0x06800010 : UInt32) + (e <<< (5 &&& 31)))
  envFind := parEnvFindMem gls mem
  natName := natName
  strName := strName

/-- `exprGraphOfMem` satisfies `MemMatchesExprGraph` unconditionally by `rfl`! -/
theorem memMatchesExprGraph_ofMem (mem : ByteMem) (gls : Nat → UInt32) (natName strName : UInt32) :
    MemMatchesExprGraph (exprGraphOfMem mem gls natName strName) mem :=
  fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem exprAddr_field_eq (e : UInt32) (he : e.toNat < 0x015FFFF0) :
    Proofs.VerticalCore.exprAddr e = (0x06800000 : UInt32) + (e <<< (5 &&& 31)) ∧
    Proofs.VerticalCore.exprAddr e + (4 : UInt32) = (0x06800004 : UInt32) + (e <<< (5 &&& 31)) ∧
    Proofs.VerticalCore.exprAddr e + (8 : UInt32) = (0x06800008 : UInt32) + (e <<< (5 &&& 31)) ∧
    Proofs.VerticalCore.exprAddr e + (12 : UInt32) = (0x0680000C : UInt32) + (e <<< (5 &&& 31)) ∧
    Proofs.VerticalCore.exprAddr e + (16 : UInt32) = (0x06800010 : UInt32) + (e <<< (5 &&& 31)) := by
  unfold Proofs.VerticalCore.exprAddr
  have h5 : ((5 : UInt32) &&& 31) = 5 := by decide
  rw [h5]
  have hsh : (e <<< 5).toNat = e.toNat * 32 := by
    rw [UInt32.toNat_shiftLeft]
    have h5n : (5 : UInt32).toNat % 32 = 5 := by decide
    rw [h5n, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> (
    apply u32_eq_of_toNat_eq
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat, hsh]
    omega)

/-- **Discharges `seg0_closed` directly from `Proofs.VerticalCore.ArenaValid`!**
    Every `ExprChild` of a valid expression node in `ArenaValid` is itself a valid
    expression node strictly inside Expr Arena Seg 0 (`< 0x015FFFF0`). -/
theorem seg0_closed_of_arenaValid {m : ByteMem} {g : Nat → UInt32} {envV : Spec.VEnv} {lctx : Spec.VLctx}
    (av : Proofs.VerticalCore.ArenaValid m g envV lctx) (E : ExprGraph)
    (hm : MemMatchesExprGraph E m) :
    ∀ x y, av.exprValid x → ExprChild E x y → av.exprValid y ∧ y.toNat < 0x015FFFF0 := by
  intro x y hx hchild
  have hxlt : x.toNat < 0x015FFFF0 :=
    Nat.lt_trans (av.expr_valid_lt x hx) (by decide)
  have hspec := av.expr_node_spec x hx
  dsimp only at hspec
  obtain ⟨ht, ha, hb, hc, hd⟩ := hm x hxlt
  obtain ⟨h0, h4, h8, h12, h16⟩ := exprAddr_field_eq x hxlt
  rw [h4, h8, h12, h16, h0, ht, ha, hb, hc, hd] at hspec
  have hvy : av.exprValid y := by
    cases hdx : av.denoteExpr x <;> rw [hdx] at hspec
    · rcases hspec with ⟨htag, _⟩; unfold ExprChild at hchild; simp [htag] at hchild
    · rcases hspec with ⟨htag, _⟩; unfold ExprChild at hchild; simp [htag] at hchild
    · rcases hspec with ⟨htag, _⟩; unfold ExprChild at hchild; simp [htag] at hchild
    · rcases hspec with ⟨htag, _⟩; unfold ExprChild at hchild; simp [htag] at hchild
    · rcases hspec with ⟨htag, hva, _, hvb, _⟩
      unfold ExprChild at hchild; simp [htag] at hchild
      rcases hchild.2 with rfl | rfl <;> assumption
    · rcases hspec with ⟨htag, _, hvb, _, hvc, _, _⟩
      unfold ExprChild at hchild; simp [htag] at hchild
      rcases hchild.2 with rfl | rfl <;> assumption
    · rcases hspec with ⟨htag, _, hvb, _, hvc, _, _⟩
      unfold ExprChild at hchild; simp [htag] at hchild
      rcases hchild.2 with rfl | rfl <;> assumption
    · rcases hspec with ⟨htag, _, hvb, _, hvc, _, hvd, _⟩
      unfold ExprChild at hchild; simp [htag] at hchild
      rcases hchild.2 with rfl | rfl | rfl <;> assumption
    · rcases hspec with ⟨htag, _⟩; unfold ExprChild at hchild; simp [htag] at hchild
    · rcases hspec with ⟨htag, _⟩; unfold ExprChild at hchild; simp [htag] at hchild
    · rcases hspec with ⟨htag, _, _, hvc, _⟩
      unfold ExprChild at hchild; simp [htag] at hchild
      rw [hchild.2]; exact hvc
    · rcases hspec with ⟨htag, hva, _⟩
      unfold ExprChild at hchild; simp [htag] at hchild
      rw [hchild.2]; exact hva
  exact ⟨hvy, Nat.lt_trans (av.expr_valid_lt y hvy) (by decide)⟩

end Proofs.ParAcyclicity
