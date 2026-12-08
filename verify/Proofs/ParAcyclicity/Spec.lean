import Kernel
import Wasm.Hoare
import Generated.DeepKernelBytes
import Generated.VerticalBytes
import Proofs.LevelOrder.EvalHelpers

namespace Proofs.ParAcyclicity

open Wasm Kernel Generated Generated.Deep Proofs.LevelOrder

-- =============================================================================
-- 1. Mathematical Expression Graph & Declaration Acyclicity Specification
-- =============================================================================

/-- Abstract view of the immutable Expr Arena & Env during `$par_expr_decls_lt`. -/
structure ExprGraph where
  tag     : UInt32 → UInt32
  a       : UInt32 → UInt32
  b       : UInt32 → UInt32
  c       : UInt32 → UInt32
  d       : UInt32 → UInt32
  envFind : UInt32 → UInt32
  natName : UInt32
  strName : UInt32

/-- Immediate subexpression child relation across all 12 Lean 4 `Expr` constructors. -/
def ExprChild (E : ExprGraph) (parent child : UInt32) : Prop :=
  parent ≠ 0 ∧
  ((E.tag parent = 4 ∧ (child = E.a parent ∨ child = E.b parent)) ∨
   ((E.tag parent = 5 ∨ E.tag parent = 6) ∧ (child = E.b parent ∨ child = E.c parent)) ∨
   (E.tag parent = 7 ∧ (child = E.b parent ∨ child = E.c parent ∨ child = E.d parent)) ∨
   (E.tag parent = 10 ∧ child = E.c parent) ∨
   (E.tag parent = 11 ∧ child = E.a parent))

/-- Reflexive-transitive reachability in the expression DAG. -/
inductive Reachable (E : ExprGraph) : UInt32 → UInt32 → Prop where
  | refl (e : UInt32) : Reachable E e e
  | step {x y z : UInt32} : ExprChild E x y → Reachable E y z → Reachable E x z

/-- Node-level strict declaration-ID bound (`0 < decl_id < maxDecl`) for every
    declaration-referencing `Expr` node (`Const`, `LitNat`, `LitStr`, `Proj`). -/
def NodeDeclLt (E : ExprGraph) (maxDecl : UInt32) (e : UInt32) : Prop :=
  (E.tag e = 3  → 0 < (E.envFind (E.a e)).toNat ∧ (E.envFind (E.a e)).toNat < maxDecl.toNat) ∧
  (E.tag e = 8  → 0 < (E.envFind E.natName).toNat ∧ (E.envFind E.natName).toNat < maxDecl.toNat) ∧
  (E.tag e = 9  → 0 < (E.envFind E.strName).toNat ∧ (E.envFind E.strName).toNat < maxDecl.toNat) ∧
  (E.tag e = 10 → 0 < (E.envFind (E.a e)).toNat ∧ (E.envFind (E.a e)).toNat < maxDecl.toNat)

/-- Full subgraph acyclicity / non-forward-reference property:
    every non-null node reachable from `root` satisfies `NodeDeclLt E maxDecl`. -/
def AllDeclsLt (E : ExprGraph) (maxDecl : UInt32) (root : UInt32) : Prop :=
  ∀ e, Reachable E root e → e ≠ 0 → NodeDeclLt E maxDecl e

theorem AllDeclsLt.mono {E : ExprGraph} {m1 m2 root : UInt32}
    (hle : m1 ≤ m2) (h : AllDeclsLt E m1 root) : AllDeclsLt E m2 root := by
  intro e hr hne
  have hm := UInt32.le_iff_toNat_le.mp hle
  obtain ⟨h3, h8, h9, h10⟩ := h e hr hne
  exact ⟨fun ht => ⟨(h3 ht).1, Nat.lt_of_lt_of_le (h3 ht).2 hm⟩,
         fun ht => ⟨(h8 ht).1, Nat.lt_of_lt_of_le (h8 ht).2 hm⟩,
         fun ht => ⟨(h9 ht).1, Nat.lt_of_lt_of_le (h9 ht).2 hm⟩,
         fun ht => ⟨(h10 ht).1, Nat.lt_of_lt_of_le (h10 ht).2 hm⟩⟩

theorem AllDeclsLt.zero (E : ExprGraph) (maxDecl : UInt32) : AllDeclsLt E maxDecl 0 := by
  intro e hr hne
  cases hr with
  | refl => exact absurd rfl hne
  | step hc _ => exact absurd rfl hc.1

/-- Closed-set acyclicity induction: if `S` is closed under `ExprChild` (modulo `0` and
    already-verified `AllDeclsLt` subgraphs) and every `x ∈ S` satisfies `NodeDeclLt`,
    then every `x ∈ S` satisfies `AllDeclsLt E maxDecl x`! -/
theorem allDeclsLt_of_closed {E : ExprGraph} {maxDecl : UInt32} {S : UInt32 → Prop}
    (hnode : ∀ x, S x → x ≠ 0 → NodeDeclLt E maxDecl x)
    (hclosed : ∀ x y, S x → ExprChild E x y → y = 0 ∨ S y ∨ AllDeclsLt E maxDecl y) :
    ∀ x, S x → AllDeclsLt E maxDecl x := by
  intro x hx e hr
  induction hr with
  | refl => exact fun hne => hnode _ hx hne
  | @step u v w huv hvw ih =>
    intro hne
    rcases hclosed u v hx huv with rfl | hSv | hAllV
    · exact AllDeclsLt.zero E maxDecl w hvw hne
    · exact ih hSv hne
    · exact hAllV w hvw hne

-- =============================================================================
-- 2. Exact Decoded ASTs from Real Extracted Wasm32 Bytecode (Proved by `rfl`!)
-- =============================================================================

/-- Exact decoded ASTs of `$chk_expr_tag`, `$chk_expr_a`, `$chk_expr_b`, `$chk_expr_c`, `$chk_expr_d` (16 bytes each). -/
theorem decode_chk_expr_tag :
    Decode.decodeBody rawBody_chk_expr_tag = some {
      numLocals := 0
      instrs := [.i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
    } := by rfl

theorem decode_chk_expr_a :
    Decode.decodeBody rawBody_chk_expr_a = some {
      numLocals := 0
      instrs := [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
    } := by rfl

theorem decode_chk_expr_b :
    Decode.decodeBody rawBody_chk_expr_b = some {
      numLocals := 0
      instrs := [.i32Const 0x06800008, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
    } := by rfl

theorem decode_chk_expr_c :
    Decode.decodeBody rawBody_chk_expr_c = some {
      numLocals := 0
      instrs := [.i32Const 0x0680000C, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
    } := by rfl

theorem decode_chk_expr_d :
    Decode.decodeBody rawBody_chk_expr_d = some {
      numLocals := 0
      instrs := [.i32Const 0x06800010, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
    } := by rfl

/-- Exact decoded AST of `$chk_spb_push` (47 bytes, func idx 206). -/
def chkSpbPushInstrs : List Instr := [
  .globalGet Deep.GlobalId.g_sp_b, .localSet 1,
  .localGet 1, .i32Const 0x3BFFFFF0, .i32GeU,
  .ifElse .empty [
    .i32Const 13, .localGet 1, .i32Const 0, .call Generated.FuncId.set_error,
    .i32Const 0, .ret
  ] [],
  .localGet 1, .localGet 0, .i32Store 2 0,
  .localGet 1, .i32Const 4, .i32Add, .globalSet Deep.GlobalId.g_sp_b,
  .i32Const 1
]

theorem decode_chk_spb_push :
    Decode.decodeBody rawBody_chk_spb_push = some {
      numLocals := 1
      instrs := chkSpbPushInstrs
    } := by rfl

/-- Exact 3-way byte decomposition of the 606-byte `rawBody_par_expr_decls_lt`:
    - `parPrefixBytes` (583 bytes): locals + setup + `(block $fail (block $done (loop $lp ...)) ... (return 1))`
    - `parMemFillBytes` (16 bytes): `(memory.fill 0x38400000 0 0x00400000)` on `$fail` only
    - `parFailSuffixBytes` (7 bytes): `(global.set $g_sp_b $sp_base) (i32.const 0) end` -/
def parPrefixBytes : List UInt8 := rawBody_par_expr_decls_lt.take 583
def parMemFillBytes : List UInt8 := (rawBody_par_expr_decls_lt.drop 583).take 16
def parFailSuffixBytes : List UInt8 := rawBody_par_expr_decls_lt.drop 599

set_option maxRecDepth 8192 in
theorem par_bytes_exact_split :
    parPrefixBytes ++ parMemFillBytes ++ parFailSuffixBytes = rawBody_par_expr_decls_lt := by rfl

set_option maxRecDepth 8192 in
theorem par_memfill_bytes_exact :
    parMemFillBytes = [
      0x41, 0x80, 0x80, 0x80, 0xc2, 0x03, -- i32.const 0x38400000
      0x41, 0x00,                         -- i32.const 0
      0x41, 0x80, 0x80, 0x80, 0x02,       -- i32.const 0x00400000
      0xfc, 0x0b, 0x00                    -- memory.fill 0
    ] := by rfl

set_option maxRecDepth 8192 in
theorem decode_par_fail_suffix :
    Decode.decodeInstrs parFailSuffixBytes (parFailSuffixBytes.length + 1) =
      some ([.localGet 2, .globalSet Deep.GlobalId.g_sp_b, .i32Const 0], 0x0b, []) := by rfl

/-- Loop body chunks of `$par_expr_decls_lt` (606 bytes, inlined Expr Seg-0 loads + fast leaf skip). -/
def parLoopHeader : List Instr := [
  .globalGet Deep.GlobalId.g_sp_b, .localGet 2, .i32LeU, .brIf 1,
  .globalGet Deep.GlobalId.g_sp_b, .i32Const 4, .i32Sub, .globalSet Deep.GlobalId.g_sp_b,
  .globalGet Deep.GlobalId.g_sp_b, .i32Load 2 0, .localSet 3,
  .localGet 3, .i32Eqz, .brIf 0,
  .localGet 3, .i32Const 5, .i32Shl, .localSet 4,
  .localGet 4, .i32Load 2 0x06800000, .localSet 6,
  .localGet 6, .i32Const 2, .i32LeU, .brIf 0,
  .i32Const 0x38400000,
  .localGet 3, .i32Const 0x9E3779B1, .i32Mul, .i32Const 0x7FFFF, .i32And,
  .i32Const 3, .i32Shl, .i32Add, .localSet 5,
  .localGet 5, .i32Load 2 0, .localGet 3, .i32Eq,
  .localGet 5, .i32Load 2 4, .localGet 1, .i32LeU, .i32And,
  .ifElse .empty [.br 1] [],
  .localGet 5, .localGet 3, .i32Store 2 0,
  .localGet 5, .localGet 1, .i32Store 2 4
]

def parLoopTagApp : List Instr := [
  .localGet 6, .i32Const 4, .i32Eq,
  .ifElse .empty [
    .localGet 4, .i32Load 2 0x06800008, .call Deep.FuncId.chk_spb_push, .i32Eqz,
    .ifElse .empty [.br 4] [],
    .localGet 4, .i32Load 2 0x06800004, .call Deep.FuncId.chk_spb_push, .i32Eqz,
    .ifElse .empty [.br 4] [],
    .br 1
  ] []
]

def parLoopTagConst : List Instr := [
  .localGet 6, .i32Const 3, .i32Eq,
  .ifElse .empty [
    .localGet 4, .i32Load 2 0x06800004, .localSet 7,
    .localGet 7, .call Deep.FuncId.env_find, .localSet 8,
    .localGet 8, .i32Eqz, .localGet 8, .localGet 1, .i32GeU, .i32Or,
    .ifElse .empty [.i32Const 2, .localGet 7, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
    .br 1
  ] []
]

def parLoopTagLamForall : List Instr := [
  .localGet 6, .i32Const 5, .i32Eq, .localGet 6, .i32Const 6, .i32Eq, .i32Or,
  .ifElse .empty [
    .localGet 4, .i32Load 2 0x0680000C, .call Deep.FuncId.chk_spb_push, .i32Eqz,
    .ifElse .empty [.br 4] [],
    .localGet 4, .i32Load 2 0x06800008, .call Deep.FuncId.chk_spb_push, .i32Eqz,
    .ifElse .empty [.br 4] [],
    .br 1
  ] []
]

def parLoopTagLet : List Instr := [
  .localGet 6, .i32Const 7, .i32Eq,
  .ifElse .empty [
    .localGet 4, .i32Load 2 0x06800010, .call Deep.FuncId.chk_spb_push, .i32Eqz,
    .ifElse .empty [.br 4] [],
    .localGet 4, .i32Load 2 0x0680000C, .call Deep.FuncId.chk_spb_push, .i32Eqz,
    .ifElse .empty [.br 4] [],
    .localGet 4, .i32Load 2 0x06800008, .call Deep.FuncId.chk_spb_push, .i32Eqz,
    .ifElse .empty [.br 4] [],
    .br 1
  ] []
]

def parLoopTagLitNat : List Instr := [
  .localGet 6, .i32Const 8, .i32Eq,
  .ifElse .empty [
    .localGet 9, .i32Const 0xFFFFFFFF, .i32Eq,
    .ifElse .empty [
      .i32Const 0, .i32Const 0x0074614E, .i32Const 0, .i32Const 3,
      .call Deep.FuncId.chk_mk_name_u32x2, .localSet 7,
      .localGet 7, .call Deep.FuncId.env_find, .localSet 9
    ] [],
    .localGet 9, .i32Eqz, .localGet 9, .localGet 1, .i32GeU, .i32Or,
    .ifElse .empty [.i32Const 2, .localGet 3, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
    .br 1
  ] []
]

def parLoopTagLitStr : List Instr := [
  .localGet 6, .i32Const 9, .i32Eq,
  .ifElse .empty [
    .localGet 10, .i32Const 0xFFFFFFFF, .i32Eq,
    .ifElse .empty [
      .i32Const 0, .i32Const 0x69727453, .i32Const 0x0000676E, .i32Const 6,
      .call Deep.FuncId.chk_mk_name_u32x2, .localSet 7,
      .localGet 7, .call Deep.FuncId.env_find, .localSet 10
    ] [],
    .localGet 10, .i32Eqz, .localGet 10, .localGet 1, .i32GeU, .i32Or,
    .ifElse .empty [.i32Const 2, .localGet 3, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
    .br 1
  ] []
]

def parLoopTagProj : List Instr := [
  .localGet 6, .i32Const 10, .i32Eq,
  .ifElse .empty [
    .localGet 3, .call Deep.FuncId.chk_expr_a, .localSet 7,
    .localGet 7, .call Deep.FuncId.env_find, .localSet 8,
    .localGet 8, .i32Eqz, .localGet 8, .localGet 1, .i32GeU, .i32Or,
    .ifElse .empty [.i32Const 2, .localGet 7, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
    .localGet 3, .call Deep.FuncId.chk_expr_c, .call Deep.FuncId.chk_spb_push, .i32Eqz,
    .ifElse .empty [.br 4] [],
    .br 1
  ] []
]

def parLoopTagMData : List Instr := [
  .localGet 6, .i32Const 11, .i32Eq,
  .ifElse .empty [
    .localGet 3, .call Deep.FuncId.chk_expr_a, .call Deep.FuncId.chk_spb_push, .i32Eqz,
    .ifElse .empty [.br 4] [],
    .br 1
  ] []
]

def parLoopTagsAll : List Instr :=
  parLoopTagApp ++ parLoopTagConst ++ parLoopTagLamForall ++
  parLoopTagLet ++ parLoopTagLitNat ++ parLoopTagLitStr ++ parLoopTagProj ++
  parLoopTagMData ++ [.br 0]

def parExprDeclsLtLoopBody : List Instr :=
  parLoopHeader ++ parLoopTagsAll

def parExprDeclsLtPrefixInstrs : List Instr := [
  .localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
  .globalGet Deep.GlobalId.g_sp_b, .localSet 2,
  .i32Const 0xFFFFFFFF, .localSet 9,
  .i32Const 0xFFFFFFFF, .localSet 10,
  .localGet 0, .call Deep.FuncId.chk_spb_push, .i32Eqz,
  .ifElse .empty [.i32Const 0, .ret] [],
  .block .empty [
    .block .empty [.loop .empty parExprDeclsLtLoopBody],
    .localGet 2, .globalSet Deep.GlobalId.g_sp_b,
    .i32Const 1, .ret
  ]
]

set_option maxRecDepth 8192 in
/-- Exact decoded AST of the 583-byte traversal & `return 1` prefix of `$par_expr_decls_lt` (proved by `rfl`). -/
theorem decode_par_expr_decls_lt_prefix :
    Decode.decodeBody (parPrefixBytes ++ [0x0b]) = some {
      numLocals := 9
      instrs := parExprDeclsLtPrefixInstrs
    } := by rfl


theorem byteEvalInstrs_load32_none_absurd {env : ModuleEnv} {fuel align : Nat}
    {off base ea : UInt32} {locs gls : Nat → UInt32} {mem : ByteMem}
    {rest : List UInt32} {is : List Instr} {ctrl : Control} {st' : ByteState}
    (heff : effectiveAddr base off = some ea) (hld : mem.load32 ea = none)
    (h : byteEvalInstrs env fuel (.i32Load align off :: is)
      { locals := locs, globals := gls, mem := mem, stack := base :: rest } = .ok ctrl st') : False := by
  cases fuel with
  | zero => simp [byteEvalInstrs] at h
  | succ f =>
    cases f with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at h
    | succ f' => simp [byteEvalInstrs, byteEvalInstr, heff, hld] at h

theorem byteEvalInstrs_store32_none_absurd {env : ModuleEnv} {fuel align : Nat}
    {off base val ea : UInt32} {locs gls : Nat → UInt32} {mem : ByteMem}
    {rest : List UInt32} {is : List Instr} {ctrl : Control} {st' : ByteState}
    (heff : effectiveAddr base off = some ea) (hst : mem.store32 ea val = none)
    (h : byteEvalInstrs env fuel (.i32Store align off :: is)
      { locals := locs, globals := gls, mem := mem, stack := val :: base :: rest } = .ok ctrl st') : False := by
  cases fuel with
  | zero => simp [byteEvalInstrs] at h
  | succ f =>
    cases f with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at h
    | succ f' => simp [byteEvalInstrs, byteEvalInstr, heff, hst] at h


end Proofs.ParAcyclicity
