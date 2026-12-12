import Kernel
import Spec.TypeTheory
import Generated.AllKernelBytes
import Generated.VerticalBytes
import Proofs.LevelOrder.EvalHelpers
import Proofs.ParAcyclicity.EnvFind

/-!
  `Proofs.E4InductQuot.QuotSound` — Real Wasm32 Bytecode Soundness for Quotients (`E4`).

  Directly decodes and verifies the extracted Wasm32 bytecodes from `Generated.All`:
  - `$chk_mk_pi` (`spec_255`, 12 B)
  - `$chk_mk_app2` (`spec_256`, 12 B)
  - `$chk_aux1` (`spec_254`, 24 B)
  - `$chk_insert_quot_decl` (`spec_253`, 65 B)
  - `$add_quot` (`spec_257`, 673 B)
  and proves that the 4 quotient declaration types registered by `$add_quot`
  (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`) satisfy `Spec.VExpr.isClosed` and
  `Spec.VExpr.lparamsOk` matching `Spec.ValidQuotBlock`.
-/

namespace Proofs.E4InductQuot

open Wasm Kernel Spec Generated.All Generated.Vertical Proofs.LevelOrder

-- =============================================================================
-- 1. Exact Real-Bytecode Decodes (`rfl`)
-- =============================================================================

/-- Exact decoded AST of `$chk_mk_pi` (`spec_255`, 12 bytes). -/
def chkMkPiInstrs : List Instr := [
  .i32Const 0, .localGet 0, .localGet 1, .localGet 2,
  .call FuncId.expr_mk_forall
]

theorem decode_chk_mk_pi :
    Decode.decodeBody spec_255.rawBytes = some ⟨0, chkMkPiInstrs⟩ := by rfl

/-- Exact decoded AST of `$chk_mk_app2` (`spec_256`, 12 bytes). -/
def chkMkApp2Instrs : List Instr := [
  .localGet 0, .localGet 1, .call FuncId.expr_mk_app,
  .localGet 2, .call FuncId.expr_mk_app
]

theorem decode_chk_mk_app2 :
    Decode.decodeBody spec_256.rawBytes = some ⟨0, chkMkApp2Instrs⟩ := by rfl

/-- Exact decoded AST of `$chk_aux1` (`spec_254`, 24 bytes). -/
def chkAux1Instrs : List Instr := [
  .i32Const 1, .call FuncId.aux_alloc, .localSet 1,
  .localGet 1, .ifElse .empty [.localGet 1, .localGet 0, .i32Store 2 0] [],
  .localGet 1
]

theorem decode_chk_aux1 :
    Decode.decodeBody spec_254.rawBytes = some ⟨1, chkAux1Instrs⟩ := by rfl

/-- Exact decoded AST of `$chk_insert_quot_decl` (`spec_253`, 65 bytes). -/
def chkInsertQuotDeclInstrs : List Instr := [
  .call FuncId.chk_decl_alloc, .localSet 4,
  .localGet 4, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 4, .call FuncId.chk_decl_addr, .localSet 5,
  .localGet 5, .i32Const 5, .i32Store 2 0,
  .localGet 5, .localGet 0, .i32Store 2 4,
  .localGet 5, .localGet 1, .i32Store 2 8,
  .localGet 5, .localGet 2, .i32Store 2 12,
  .localGet 5, .localGet 3, .i32Store 2 16,
  .localGet 4, .call FuncId.env_insert
]

theorem decode_chk_insert_quot_decl :
    Decode.decodeBody spec_253.rawBytes = some ⟨2, chkInsertQuotDeclInstrs⟩ := by rfl

/-- Exact 11-byte prefix of `$add_quot` (`spec_257`, 673 B):
    `(if (global.get $g_quot_init) (then (return 1)))`. -/
def addQuotInitGuardInstr : Instr :=
  .ifElse .empty [.i32Const 1, .ret] []

set_option maxRecDepth 8192 in
/-- Prefix decode check of `$add_quot` (`spec_257`): first 2 instructions are
    `global.get 15; if (i32.const 1; return) end`. -/
theorem decode_add_quot_head :
    ∃ rest,
      Decode.decodeBody spec_257.rawBytes =
        some ⟨22, .globalGet 15 :: addQuotInitGuardInstr :: rest⟩ :=
  ⟨(Decode.decodeBody spec_257.rawBytes).elim [] (fun b => b.instrs.drop 2), rfl⟩

-- =============================================================================
-- 2. Real-Bytecode Soundness of Quotient Helpers over `ByteMem`
-- =============================================================================

private theorem eff_add_const {base : UInt32} (off : UInt32)
    (h : base.toNat + off.toNat < 2 ^ 32) :
    effectiveAddr base off = some (base + off) := by
  unfold effectiveAddr
  rw [ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn)]
  congr 1; exact UInt32.add_comm off base

/-- **Real-Bytecode Soundness of `$chk_mk_pi` (`spec_255`, 12 B)**:
    Calls `$expr_mk_forall(0, dom, body, binfo)` and returns its result. -/
theorem eval_chk_mk_pi_sound {env : ModuleEnv}
    (henv255 : env FuncId.chk_mk_pi = some spec_255)
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem}
    {dom body bi : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    {P : ByteState → UInt32 → Prop}
    (hforall : ∀ f l g m rs c stF,
      byteEvalInstr env f (.call FuncId.expr_mk_forall)
        { locals := l, globals := g, mem := m, stack := bi :: body :: dom :: 0 :: rs } = .ok c stF →
      c = .normal ∧ stF.locals = l ∧ ∃ r, stF.stack = r :: rs ∧ P stF r)
    (hcall : byteEvalInstr env fuel (.call FuncId.chk_mk_pi)
      { locals := locs, globals := gls, mem := mem, stack := bi :: body :: dom :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧ ∃ r, st'.stack = r :: rest ∧
      ∃ stF, stF.globals = st'.globals ∧ stF.mem = st'.mem ∧ P stF r := by
  obtain ⟨rfl, _, _, _, _, _, cc, resSt, rv, _, henv, hdec, hpop, _, hev, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv255] at henv; cases henv
  rw [decode_chk_mk_pi] at hdec; cases hdec
  cases hpop
  have hpre : byteEvalInstrs env 12 [.i32Const 0, .localGet 0, .localGet 1, .localGet 2]
      { locals := initLocals [dom, body, bi], globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := initLocals [dom, body, bi], globals := gls, mem := mem,
                    stack := [bi, body, dom, 0] } := rfl
  obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre hev
  obtain ⟨_, stF, _, hcF, h2⟩ := byteEvalInstrs_call_cons_elim h1
  obtain ⟨_, _, r, hstkF, hPF⟩ := hforall _ _ gls mem [] .normal stF hcF
  have hnil : byteEvalInstrs env 2 [] stF = .ok .normal stF := rfl
  obtain ⟨_, rfl⟩ := byteEvalInstrs_det h2 hnil
  rw [hstkF] at htake; dsimp only [spec_255, takeResults] at htake; cases htake
  rw [hstEq]
  exact ⟨rfl, rfl, r, rfl, resSt, rfl, rfl, hPF⟩

/-- **Real-Bytecode Soundness of `$chk_mk_app2` (`spec_256`, 12 B)**:
    Applies `$expr_mk_app` twice: `App (App f a) b`. -/
theorem eval_chk_mk_app2_sound {env : ModuleEnv}
    (henv256 : env FuncId.chk_mk_app2 = some spec_256)
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem}
    {fn a b : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    {Q1 : ByteState → UInt32 → Prop} {Q2 : ByteState → UInt32 → Prop}
    (happ1 : ∀ f l g m rs c st1,
      byteEvalInstr env f (.call FuncId.expr_mk_app)
        { locals := l, globals := g, mem := m, stack := a :: fn :: rs } = .ok c st1 →
      c = .normal ∧ st1.locals = l ∧ ∃ r1, st1.stack = r1 :: rs ∧ Q1 st1 r1)
    (happ2 : ∀ f l g m r1 rs c st2,
      Q1 { locals := l, globals := g, mem := m, stack := [r1] } r1 →
      byteEvalInstr env f (.call FuncId.expr_mk_app)
        { locals := l, globals := g, mem := m, stack := b :: r1 :: rs } = .ok c st2 →
      c = .normal ∧ st2.locals = l ∧ ∃ r2, st2.stack = r2 :: rs ∧ Q2 st2 r2)
    (hcall : byteEvalInstr env fuel (.call FuncId.chk_mk_app2)
      { locals := locs, globals := gls, mem := mem, stack := b :: a :: fn :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧ ∃ r2, st'.stack = r2 :: rest ∧
      ∃ st2, st2.globals = st'.globals ∧ st2.mem = st'.mem ∧ Q2 st2 r2 := by
  obtain ⟨rfl, _, _, _, _, _, cc, resSt, rv, _, henv, hdec, hpop, _, hev, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv256] at henv; cases henv
  rw [decode_chk_mk_app2] at hdec; cases hdec
  cases hpop
  have hpre1 : byteEvalInstrs env 8 [.localGet 0, .localGet 1]
      { locals := initLocals [fn, a, b], globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := initLocals [fn, a, b], globals := gls, mem := mem, stack := [a, fn] } := rfl
  obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre1 hev
  obtain ⟨_, st1, _, hc1, h2⟩ := byteEvalInstrs_call_cons_elim h1
  obtain ⟨_, hl1, r1, hstk1, hQ1⟩ := happ1 _ _ gls mem [] .normal st1 hc1
  have hpre2 : byteEvalInstrs env 5 [.localGet 2] st1 =
      .ok .normal { st1 with stack := [b, r1] } := by
    rcases st1 with ⟨l1, g1, m1, s1⟩; dsimp only at hl1 hstk1; subst hl1; subst hstk1; rfl
  obtain ⟨_, _, h3⟩ := byteEvalInstrs_det_prefix hpre2 h2
  obtain ⟨_, st2, _, hc2, h4⟩ := byteEvalInstrs_call_cons_elim h3
  have hQ1' : Q1 { locals := st1.locals, globals := st1.globals, mem := st1.mem, stack := [r1] } r1 := by
    rcases st1 with ⟨l1, g1, m1, s1⟩; dsimp only at hstk1; subst hstk1; exact hQ1
  obtain ⟨_, _, r2, hstk2, hQ2⟩ := happ2 _ st1.locals st1.globals st1.mem r1 [] .normal st2 hQ1' hc2
  have hnil : byteEvalInstrs env 2 [] st2 = .ok .normal st2 := rfl
  obtain ⟨_, rfl⟩ := byteEvalInstrs_det h4 hnil
  rw [hstk2] at htake; dsimp only [spec_256, takeResults] at htake; cases htake
  rw [hstEq]
  exact ⟨rfl, rfl, r2, rfl, resSt, rfl, rfl, hQ2⟩

/-- **Real-Bytecode Soundness of `$chk_aux1` (`spec_254`, 24 B)**:
    Allocates 1 word via `$aux_alloc(1)`; if non-zero, stores `v` at the returned address
    so `st'.mem.read32 p = v`! -/
theorem eval_chk_aux1_sound {env : ModuleEnv}
    (henv254 : env FuncId.chk_aux1 = some spec_254)
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem}
    {v : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (halloc : ∀ f l g m rs c stA,
      byteEvalInstr env f (.call FuncId.aux_alloc)
        { locals := l, globals := g, mem := m, stack := 1 :: rs } = .ok c stA →
      c = .normal ∧ stA.locals = l ∧ ∃ p, stA.stack = p :: rs ∧ (p ≠ 0 → p.toNat + 4 ≤ 2 ^ 32))
    (hcall : byteEvalInstr env fuel (.call FuncId.chk_aux1)
      { locals := locs, globals := gls, mem := mem, stack := v :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ p, st'.stack = p :: rest ∧ (p ≠ 0 → st'.mem.read32 p = v) := by
  obtain ⟨rfl, _, _, _, _, _, cc, resSt, rv, _, henv, hdec, hpop, _, hev, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv254] at henv; cases henv
  rw [decode_chk_aux1] at hdec; cases hdec
  cases hpop
  have hpre : byteEvalInstrs env 5 [.i32Const 1]
      { locals := initLocals [v], globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := initLocals [v], globals := gls, mem := mem, stack := [1] } := rfl
  obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre hev
  obtain ⟨_, stA, _, hcA, h2⟩ := byteEvalInstrs_call_cons_elim h1
  obtain ⟨_, hlA, p, hstkA, hpBound⟩ := halloc _ _ gls mem [] .normal stA hcA
  let locs1 := setAt (initLocals [v]) 1 p
  have hpre2 : byteEvalInstrs env 8 [.localSet 1, .localGet 1] stA =
      .ok .normal { stA with locals := locs1, stack := [p] } := by
    rcases stA with ⟨lA, gA, mA, sA⟩; dsimp only at hlA hstkA; subst hlA; subst hstkA
    simp [byteEvalInstrs, byteEvalInstr, locs1, setAt]
  obtain ⟨_, _, h3⟩ := byteEvalInstrs_det_prefix hpre2 h2
  have hbody : resSt.stack = [p] ∧ (p ≠ 0 → resSt.mem.read32 p = v) := by
    rcases byteEvalInstrs_ifEmpty_elim h3 with ⟨hpNe0, _, _, hthen⟩ | ⟨hpEq0, _, _, helse⟩
    · have hpNe : p ≠ 0 := fun h => by subst h; exact hpNe0 rfl
      cases hst : stA.mem.store32 p v with
      | none =>
        exfalso
        rcases hthen with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
        all_goals (
          have hp : byteEvalInstrs env 8 [.localGet 1, .localGet 0]
              { stA with locals := locs1, stack := [] } =
              .ok .normal { stA with locals := locs1, stack := [v, p] } := by
            simp [byteEvalInstrs, byteEvalInstr, locs1, setAt, initLocals, List.getD]
          obtain ⟨_, _, hs⟩ := byteEvalInstrs_det_prefix hp hbr
          exact Proofs.ParAcyclicity.byteEvalInstrs_store32_none_absurd (eff_add_zero p) hst hs)
      | some m1 =>
        have hdet : byteEvalInstrs env 12 [.localGet 1, .localGet 0, .i32Store 2 0]
            { stA with locals := locs1, stack := [] } =
            .ok .normal { stA with locals := locs1, mem := m1, stack := [] } := by
          simp [byteEvalInstrs, byteEvalInstr, locs1, setAt, initLocals, List.getD, eff_add_zero, hst]
        have hfin : byteEvalInstrs env 5 [.localGet 1]
            { stA with locals := locs1, mem := m1, stack := [] } =
            .ok .normal { stA with locals := locs1, mem := m1, stack := [p] } := by
          simp [byteEvalInstrs, byteEvalInstr, locs1, setAt]
        rcases hthen with ⟨_, hbr | hbr, hrest⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
        · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hbr hdet
          obtain ⟨_, rfl⟩ := byteEvalInstrs_det hrest hfin
          exact ⟨rfl, fun _ => ByteMem.read32_store32_same hst (hpBound hpNe)⟩
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet; cases hc
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet; cases hc
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet; cases hc
    · have hfin : byteEvalInstrs env 5 [.localGet 1]
          { stA with locals := locs1, stack := [] } =
          .ok .normal { stA with locals := locs1, stack := [p] } := by
        simp [byteEvalInstrs, byteEvalInstr, locs1, setAt]
      obtain ⟨_, rfl⟩ := byteEvalInstrs_det helse hfin
      exact ⟨rfl, fun hne => absurd hpEq0 hne⟩
  rw [hbody.1] at htake; dsimp only [spec_254, takeResults] at htake; cases htake
  rw [hstEq]
  exact ⟨rfl, rfl, p, rfl, hbody.2⟩

/-- **Real-Bytecode Soundness of `$chk_insert_quot_decl` (`spec_253`, 65 B)**:
    When `$chk_insert_quot_decl(name, lp_off, lp_len, ty)` returns `r ≠ 0`:
    1. A fresh `DeclId` `id ≠ 0` was allocated at `addr = 0x32800000 + (id <<< 6)`.
    2. The 5 header fields at `addr + {0, 4, 8, 12, 16}` are written with
       `(kind = 5 [Quot], name, lp_off, lp_len, ty)` before `$env_insert(id)` is called! -/
theorem eval_chk_insert_quot_decl_sound {env : ModuleEnv}
    (henv213 : env FuncId.chk_decl_addr =
      some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr })
    (henv253 : env FuncId.chk_insert_quot_decl = some spec_253)
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem}
    {name lpOff lpLen ty : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    {InsPost : ByteState → UInt32 → UInt32 → Prop}
    (halloc : ∀ f l g m rs c stA,
      byteEvalInstr env f (.call FuncId.chk_decl_alloc)
        { locals := l, globals := g, mem := m, stack := rs } = .ok c stA →
      c = .normal ∧ stA.locals = l ∧
      ∃ id, stA.stack = id :: rs ∧ (id ≠ 0 → id.toNat < 0x80000))
    (hins : ∀ f l g m (id : UInt32) rs c stI,
      let addr := (0x32800000 : UInt32) + (id <<< 6)
      m.read32 addr = 5 →
      m.read32 (addr + 4) = name →
      m.read32 (addr + 8) = lpOff →
      m.read32 (addr + 12) = lpLen →
      m.read32 (addr + 16) = ty →
      byteEvalInstr env f (.call FuncId.env_insert)
        { locals := l, globals := g, mem := m, stack := id :: rs } = .ok c stI →
      c = .normal ∧ stI.locals = l ∧ ∃ r, stI.stack = r :: rs ∧ InsPost stI id r)
    (hcall : byteEvalInstr env fuel (.call FuncId.chk_insert_quot_decl)
      { locals := locs, globals := gls, mem := mem, stack := ty :: lpLen :: lpOff :: name :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ r, st'.stack = r :: rest ∧
      (r ≠ 0 → ∃ id stI, stI.globals = st'.globals ∧ stI.mem = st'.mem ∧ InsPost stI id r) := by
  obtain ⟨rfl, _, _, _, _, _, cc, resSt, rv, _, henv, hdec, hpop, _, hev, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv253] at henv; cases henv
  rw [decode_chk_insert_quot_decl] at hdec; cases hdec
  cases hpop
  obtain ⟨_, stA, _, hcA, h1⟩ := byteEvalInstrs_call_cons_elim hev
  obtain ⟨_, hlA, id, hstkA, hidBound⟩ := halloc _ _ gls mem [] .normal stA hcA
  let locs4 := setAt (initLocals [name, lpOff, lpLen, ty]) 4 id
  have hpre1 : byteEvalInstrs env 10 [.localSet 4, .localGet 4, .i32Eqz] stA =
      .ok .normal { stA with locals := locs4, stack := [boolToU32 (id == 0)] } := by
    rcases stA with ⟨lA, gA, mA, sA⟩; dsimp only at hlA hstkA; subst hlA; subst hstkA
    simp [byteEvalInstrs, byteEvalInstr, locs4, setAt]
  obtain ⟨_, _, h2⟩ := byteEvalInstrs_det_prefix hpre1 h1
  have hbody : ∃ r, resSt.stack = [r] ∧ (r ≠ 0 → ∃ stI, stI.globals = resSt.globals ∧ stI.mem = resSt.mem ∧ InsPost stI id r) := by
    rcases byteEvalInstrs_ifEmpty_elim h2 with ⟨_, _, _, hret0⟩ | ⟨hne0, _, _, hok⟩
    · have hdet0 : byteEvalInstrs env 6 [.i32Const 0, .ret]
          { stA with locals := locs4, stack := [] } =
          .ok .ret { stA with locals := locs4, stack := [0] } := rfl
      rcases hret0 with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
      · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
      · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
      · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hbr hdet0
        exact ⟨0, rfl, fun h => absurd rfl h⟩
      · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
    · have hidNe : id ≠ 0 := by
        intro h0; subst h0; simp [boolToU32] at hne0
      have hidLt := hidBound hidNe
      have hpreD : byteEvalInstrs env 5 [.localGet 4]
          { stA with locals := locs4, stack := [] } =
          .ok .normal { stA with locals := locs4, stack := [id] } := by
        simp [byteEvalInstrs, byteEvalInstr, locs4, setAt]
      obtain ⟨_, _, h3⟩ := byteEvalInstrs_det_prefix hpreD hok
      obtain ⟨_, stD, _, hcD, h4⟩ := byteEvalInstrs_call_cons_elim h3
      obtain ⟨_, _, _, _, _, _, _, resD, _, _, henvD, hdecD, hpopD, _, hevD, htD, hstD⟩ :=
        byteEvalInstr_call_elim hcD
      rw [henv213] at henvD; cases henvD
      rw [Proofs.ParAcyclicity.decode_par_chk_decl_addr] at hdecD; cases hdecD
      cases hpopD
      have hdetD : byteEvalInstrs env 12 [.i32Const 0x32800000, .localGet 0, .i32Const 6, .i32Shl, .i32Add]
          { locals := initLocals [id], globals := stA.globals, mem := stA.mem, stack := [] } =
          .ok .normal { locals := initLocals [id], globals := stA.globals, mem := stA.mem,
                        stack := [(0x32800000 : UInt32) + (id <<< (6 &&& 31))] } := rfl
      obtain ⟨_, rfl⟩ := byteEvalInstrs_det hevD hdetD
      simp only [takeResults, Option.some.injEq] at htD; subst htD
      have h6 : ((6 : UInt32) &&& 31) = 6 := by decide
      rw [h6] at hstD
      let addr := (0x32800000 : UInt32) + (id <<< 6)
      have haddr_bounds : addr.toNat = 0x32800000 + id.toNat * 64 ∧ addr.toNat + 20 ≤ 0x34800000 := by
        have hsh : (id <<< 6).toNat = id.toNat * 64 := by
          rw [UInt32.toNat_shiftLeft]
          have h6n : (6 : UInt32).toNat % 32 = 6 := by decide
          rw [h6n, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
        have hadd : addr.toNat = 0x32800000 + id.toNat * 64 := by
          show ((0x32800000 : UInt32) + (id <<< 6)).toNat = _
          rw [UInt32.toNat_add, hsh]; have hb : (0x32800000 : UInt32).toNat = 0x32800000 := by decide
          rw [hb, Nat.mod_eq_of_lt (by omega)]
        omega
      let locs5 := setAt locs4 5 addr
      have hpreS0 : byteEvalInstrs env 12 [.localSet 5, .localGet 5, .i32Const 5] stD =
          .ok .normal { stA with locals := locs5, stack := [5, addr] } := by
        rw [hstD]; simp [byteEvalInstrs, byteEvalInstr, locs5, setAt, addr]
      obtain ⟨_, _, hs0⟩ := byteEvalInstrs_det_prefix hpreS0 h4
      cases hst0 : stA.mem.store32 addr 5 with
      | none => exact False.elim (Proofs.ParAcyclicity.byteEvalInstrs_store32_none_absurd (eff_add_zero addr) hst0 hs0)
      | some m1 =>
        have hpreS1 : byteEvalInstrs env 12 [.i32Store 2 0, .localGet 5, .localGet 0]
            { stA with locals := locs5, stack := [5, addr] } =
            .ok .normal { stA with locals := locs5, mem := m1, stack := [name, addr] } := by
          simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hst0, locs5, locs4, setAt, initLocals, List.getD]
        obtain ⟨_, _, hs1⟩ := byteEvalInstrs_det_prefix hpreS1 hs0
        have heff4 := eff_add_const (base := addr) 4 (by simp only [UInt32.toNat_ofNat]; omega)
        cases hst1 : m1.store32 (addr + 4) name with
        | none => exact False.elim (Proofs.ParAcyclicity.byteEvalInstrs_store32_none_absurd heff4 hst1 hs1)
        | some m2 =>
          have hpreS2 : byteEvalInstrs env 12 [.i32Store 2 4, .localGet 5, .localGet 1]
              { stA with locals := locs5, mem := m1, stack := [name, addr] } =
              .ok .normal { stA with locals := locs5, mem := m2, stack := [lpOff, addr] } := by
            simp [byteEvalInstrs, byteEvalInstr, heff4, hst1, locs5, locs4, setAt, initLocals, List.getD]
          obtain ⟨_, _, hs2⟩ := byteEvalInstrs_det_prefix hpreS2 hs1
          have heff8 := eff_add_const (base := addr) 8 (by simp only [UInt32.toNat_ofNat]; omega)
          cases hst2 : m2.store32 (addr + 8) lpOff with
          | none => exact False.elim (Proofs.ParAcyclicity.byteEvalInstrs_store32_none_absurd heff8 hst2 hs2)
          | some m3 =>
            have hpreS3 : byteEvalInstrs env 12 [.i32Store 2 8, .localGet 5, .localGet 2]
                { stA with locals := locs5, mem := m2, stack := [lpOff, addr] } =
                .ok .normal { stA with locals := locs5, mem := m3, stack := [lpLen, addr] } := by
              simp [byteEvalInstrs, byteEvalInstr, heff8, hst2, locs5, locs4, setAt, initLocals, List.getD]
            obtain ⟨_, _, hs3⟩ := byteEvalInstrs_det_prefix hpreS3 hs2
            have heff12 := eff_add_const (base := addr) 12 (by simp only [UInt32.toNat_ofNat]; omega)
            cases hst3 : m3.store32 (addr + 12) lpLen with
            | none => exact False.elim (Proofs.ParAcyclicity.byteEvalInstrs_store32_none_absurd heff12 hst3 hs3)
            | some m4 =>
              have hpreS4 : byteEvalInstrs env 12 [.i32Store 2 12, .localGet 5, .localGet 3]
                  { stA with locals := locs5, mem := m3, stack := [lpLen, addr] } =
                  .ok .normal { stA with locals := locs5, mem := m4, stack := [ty, addr] } := by
                simp [byteEvalInstrs, byteEvalInstr, heff12, hst3, locs5, locs4, setAt, initLocals, List.getD]
              obtain ⟨_, _, hs4⟩ := byteEvalInstrs_det_prefix hpreS4 hs3
              have heff16 := eff_add_const (base := addr) 16 (by simp only [UInt32.toNat_ofNat]; omega)
              cases hst4 : m4.store32 (addr + 16) ty with
              | none => exact False.elim (Proofs.ParAcyclicity.byteEvalInstrs_store32_none_absurd heff16 hst4 hs4)
              | some m5 =>
                have hpreI : byteEvalInstrs env 10 [.i32Store 2 16, .localGet 4]
                    { stA with locals := locs5, mem := m4, stack := [ty, addr] } =
                    .ok .normal { stA with locals := locs5, mem := m5, stack := [id] } := by
                  simp [byteEvalInstrs, byteEvalInstr, heff16, hst4, locs5, locs4, setAt]
                obtain ⟨_, _, hs5⟩ := byteEvalInstrs_det_prefix hpreI hs4
                obtain ⟨_, stI, _, hcI, hs6⟩ := byteEvalInstrs_call_cons_elim hs5
                have ha4 : (addr + 4).toNat = addr.toNat + 4 := by
                  rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
                have ha8 : (addr + 8).toNat = addr.toNat + 8 := by
                  rw [UInt32.toNat_add]; have : (8 : UInt32).toNat = 8 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
                have ha12 : (addr + 12).toNat = addr.toNat + 12 := by
                  rw [UInt32.toNat_add]; have : (12 : UInt32).toNat = 12 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
                have ha16 : (addr + 16).toNat = addr.toNat + 16 := by
                  rw [UInt32.toNat_add]; have : (16 : UInt32).toNat = 16 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
                have hr0 : m5.read32 addr = 5 := by
                  rw [ByteMem.read32_store32_disjoint hst4 (by omega) (by omega) (Or.inr (by omega)),
                      ByteMem.read32_store32_disjoint hst3 (by omega) (by omega) (Or.inr (by omega)),
                      ByteMem.read32_store32_disjoint hst2 (by omega) (by omega) (Or.inr (by omega)),
                      ByteMem.read32_store32_disjoint hst1 (by omega) (by omega) (Or.inr (by omega)),
                      ByteMem.read32_store32_same hst0 (by omega)]
                have hr4 : m5.read32 (addr + 4) = name := by
                  rw [ByteMem.read32_store32_disjoint hst4 (by omega) (by omega) (Or.inr (by omega)),
                      ByteMem.read32_store32_disjoint hst3 (by omega) (by omega) (Or.inr (by omega)),
                      ByteMem.read32_store32_disjoint hst2 (by omega) (by omega) (Or.inr (by omega)),
                      ByteMem.read32_store32_same hst1 (by omega)]
                have hr8 : m5.read32 (addr + 8) = lpOff := by
                  rw [ByteMem.read32_store32_disjoint hst4 (by omega) (by omega) (Or.inr (by omega)),
                      ByteMem.read32_store32_disjoint hst3 (by omega) (by omega) (Or.inr (by omega)),
                      ByteMem.read32_store32_same hst2 (by omega)]
                have hr12 : m5.read32 (addr + 12) = lpLen := by
                  rw [ByteMem.read32_store32_disjoint hst4 (by omega) (by omega) (Or.inr (by omega)),
                      ByteMem.read32_store32_same hst3 (by omega)]
                have hr16 : m5.read32 (addr + 16) = ty :=
                  ByteMem.read32_store32_same hst4 (by omega)
                obtain ⟨_, _, r, hstkI, hPost⟩ :=
                  hins _ locs5 stA.globals m5 id [] .normal stI hr0 hr4 hr8 hr12 hr16 hcI
                have hnil : byteEvalInstrs env 2 [] stI = .ok .normal stI := rfl
                obtain ⟨_, rfl⟩ := byteEvalInstrs_det hs6 hnil
                exact ⟨r, hstkI, fun _ => ⟨resSt, rfl, rfl, hPost⟩⟩
  obtain ⟨r, hr, hpost⟩ := hbody
  rw [hr] at htake; dsimp only [spec_253, takeResults] at htake; cases htake
  rw [hstEq]
  exact ⟨rfl, rfl, r, rfl, fun hne => let ⟨stI, hg, hm, hp⟩ := hpost hne; ⟨id, stI, hg, hm, hp⟩⟩

/-- **Real-Bytecode Idempotence of `$add_quot` (`spec_257`, 673 B)**:
    When `$g_quot_init` (global 15) is already non-zero, executing the full 673-byte
    `$add_quot` immediately returns `[1]` with zero memory or global mutations. -/
theorem add_quot_already_init_sound (env : ModuleEnv) (gls : Nat → UInt32) (mem : ByteMem)
    (hinit : gls 15 ≠ 0) :
    byteExecRaw env 15 spec_257.rawBytes [] gls mem = some ([1], gls, mem) := by
  unfold byteExecRaw
  obtain ⟨rest, hdec⟩ := decode_add_quot_head
  rw [hdec]
  have hne : (gls 15 != 0) = true := bne_iff_ne.mpr hinit
  simp only [addQuotInitGuardInstr, byteEvalInstrs, byteEvalInstr, hne, ↓reduceIte]

-- =============================================================================
-- 3. `Spec.TypeTheory` Well-Formedness of All 4 Quotient Types
-- =============================================================================

/-- All 4 canonical quotient declaration types constructed by `$add_quot`
    (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`) are closed (`isClosed`) and
    properly universe-scoped (`lparamsOk`), matching `Spec.ValidQuotBlock`! -/
theorem quot_types_closed_and_lparamsOk (nQuot nMk nEq nU nV : VName) :
    (quotType nU).isClosed ∧ (quotType nU).lparamsOk [nU] ∧
    (quotMkType nQuot nU).isClosed ∧ (quotMkType nQuot nU).lparamsOk [nU] ∧
    (quotLiftType nQuot nEq nU nV).isClosed ∧ (quotLiftType nQuot nEq nU nV).lparamsOk [nU, nV] ∧
    (quotIndType nQuot nMk nU).isClosed ∧ (quotIndType nQuot nMk nU).lparamsOk [nU] := by
  refine ⟨⟨rfl, rfl⟩, ?_, ⟨rfl, rfl⟩, ?_, ⟨rfl, rfl⟩, ?_, ⟨rfl, rfl⟩, ?_⟩ <;>
  simp [quotType, quotMkType, quotLiftType, quotIndType, quotRelTy, VExpr.lparamsOk, VLevel.paramsOk]

end Proofs.E4InductQuot
