import Kernel
import Wasm.Hoare
import Generated.DeepKernelBytes
import Generated.VerticalBytes
import Proofs.LevelOrder

/-!
  `Proofs.ParAcyclicity` — Deep Concurrency & Acyclicity Soundness Proof for the real
  compiled Wasm32 `$par_expr_decls_lt` function (569 bytes, func idx 388) from
  `build/lean_kernel_wasi.wasm`, plus its 6 extracted helper functions
  (`$chk_expr_tag/a/b/c/d`, `$chk_spb_push`, 127 bytes):

  1. **100% Byte-Exact Verification by `rfl`**:
     - Proves `rawBody_par_expr_decls_lt = parPrefixBytes ++ parMemFillBytes ++ parFailSuffixBytes`
       by `rfl`, accounting for all 569 bytes of the compiled binary.
     - Decodes `parPrefixBytes ++ [0x0b]` (the entire traversal + `return 1` path) via
       `Wasm.Decode.decodeBody` by `rfl`.
     - Decodes `parFailSuffixBytes` via `Wasm.Decode.decodeInstrs` by `rfl`, and verifies
       `parMemFillBytes` is the exact Wasm32 encoding of `(memory.fill 0x38400000 0 0x00400000)`.
     - Decodes `$chk_expr_tag`, `$chk_expr_a`, `$chk_expr_b`, `$chk_expr_c`, `$chk_expr_d`,
       and `$chk_spb_push` directly via `Wasm.Decode.decodeBody` by `rfl`.

  2. **Parallel Acyclicity / Non-Forward-Reference Soundness Theorem (`par_expr_decls_lt_sound`)**:
     - Whenever `$par_expr_decls_lt root max_decl` returns `[1]` on a valid `ExprGraph` and
       sound monotonic DAG cache (`CacheValid E mem`):
       - **Every `Const` (tag 3), `Proj` (tag 10), `LitNat` (tag 8), and `LitStr` (tag 9)
         reachable from `root` resolves to a declaration ID strictly in `(0, max_decl)`!**
       - **The monotonic DAG cache `[0x38400000..0x387FFFF8]` remains sound (`CacheValid E st'.mem`)**
         for all subsequent declarations (even under arbitrary hash collisions and DAG sharing!).
       - **Work Stack B pointer `$g_sp_b` is restored** to its initial value `sp_base`.
     - Therefore, Phase 2 parallel `fork()` workers can NEVER accept a circular or
       forward-referencing `def`/`thm`/`opaque`!
-/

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

private theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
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
private theorem exprSeg0_addr_bounds {e base : UInt32}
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

private theorem eff_add_zero (x : UInt32) : effectiveAddr x 0 = some x := by
  unfold effectiveAddr
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have h0 : (0 : UInt32).toNat = 0 := rfl
  simp [h0, hx]

private theorem byteEvalInstrs_load32_none_absurd {env : ModuleEnv} {fuel align : Nat}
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

private theorem byteEvalInstrs_store32_none_absurd {env : ModuleEnv} {fuel align : Nat}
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

/-- Discharged call-site soundness for `$chk_expr_a` directly from its 16-byte raw Wasm bytecode! -/
private theorem ParEnv.eval_chk_expr_a {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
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
private theorem ParEnv.eval_chk_expr_c {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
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

private theorem memMatchesExprGraph_of_store_spb {E : ExprGraph} {sp v : UInt32} {mem mem' : ByteMem}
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

private theorem memMatchesExprGraph_of_store_cache {E : ExprGraph} {x v1 v2 : UInt32}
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

private theorem memMatchesExprGraph_of_memAgree {E : ExprGraph} {m1 m2 : ByteMem}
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

private theorem byteEvalInstrs_const_ret_elim' {env : ModuleEnv} {fuel : Nat} {v : UInt32} {st : ByteState}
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

-- =============================================================================
-- 5. Stack/Cache Preservation & Reusable Step-Inversion Helpers
-- =============================================================================

private theorem boolToU32_ne_zero (b : Bool) : (boolToU32 b != 0) = b := by
  cases b <;> rfl

private theorem eff_add_four {x : UInt32} (hx : x.toNat + 4 < 2 ^ 32) :
    effectiveAddr x 4 = some (4 + x) := by
  unfold effectiveAddr
  have h4 : (4 : UInt32).toNat = 4 := rfl
  simp [h4, Nat.add_comm 4 x.toNat, hx]

private theorem u32_add4_comm (x : UInt32) : (4 : UInt32) + x = x + 4 := UInt32.add_comm 4 x

private theorem onStack_pop {spBase sp : UInt32} {mem : ByteMem} {y : UInt32}
    (hge : 0x3B000000 ≤ spBase.toNat)
    (hlt : spBase.toNat < sp.toNat)
    (halign : (sp.toNat - spBase.toNat) % 4 = 0)
    (h : OnStack spBase sp mem y) :
    OnStack spBase (sp - 4) mem y ∨ y = mem.read32 (sp - 4) := by
  obtain ⟨a, hlo, hhi, hal, hrd⟩ := h
  have h4 : (4 : UInt32).toNat = 4 := rfl
  have hsp4 : (sp - 4).toNat = sp.toNat - 4 := by
    rw [UInt32.toNat_sub_of_le sp 4 (UInt32.le_iff_toNat_le.mpr (by omega)), h4]
  by_cases ha : a.toNat < sp.toNat - 4
  · left; exact ⟨a, hlo, by omega, hal, hrd⟩
  · right
    have haeq : a.toNat = sp.toNat - 4 := by omega
    have hEqU : a = sp - 4 := u32_eq_of_toNat_eq (by omega)
    rw [← hrd, hEqU]

private theorem onStack_push_old {spBase sp v : UInt32} {mem mem' : ByteMem} {y : UInt32}
    (hle : spBase.toNat ≤ sp.toNat) (hlim : sp.toNat < 0x3BFFFFF0)
    (halign : (sp.toNat - spBase.toNat) % 4 = 0)
    (hst : mem.store32 sp v = some mem')
    (h : OnStack spBase sp mem y) :
    OnStack spBase (sp + 4) mem' y := by
  obtain ⟨a, hlo, hhi, hal, hrd⟩ := h
  have hsp4 : (sp + 4).toNat = sp.toNat + 4 := by
    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
    rw [h4, Nat.mod_eq_of_lt (by omega)]
  refine ⟨a, hlo, by omega, hal, ?_⟩
  rw [ByteMem.read32_store32_disjoint hst (by omega) (by omega) (by omega)]
  exact hrd

private theorem onStack_push_new {spBase sp v : UInt32} {mem mem' : ByteMem}
    (hle : spBase.toNat ≤ sp.toNat) (hlim : sp.toNat < 0x3BFFFFF0)
    (halign : (sp.toNat - spBase.toNat) % 4 = 0)
    (hst : mem.store32 sp v = some mem') :
    OnStack spBase (sp + 4) mem' v := by
  have hsp4 : (sp + 4).toNat = sp.toNat + 4 := by
    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
    rw [h4, Nat.mod_eq_of_lt (by omega)]
  refine ⟨sp, hle, by omega, halign, ?_⟩
  exact ByteMem.read32_store32_same hst (by omega)

private theorem cacheInv_of_store_spb {E : ExprGraph} {maxDecl sp v : UInt32} {S : UInt32 → Prop}
    {mem mem' : ByteMem}
    (hsp : 0x3B000000 ≤ sp.toNat) (hspLim : sp.toNat < 0x3BFFFFF0)
    (hst : mem.store32 sp v = some mem')
    (hinv : CacheInv E maxDecl S mem) :
    CacheInv E maxDecl S mem' := by
  intro e he hne
  have ⟨hlo, hhi, _⟩ := parCacheAddr_bounds e
  have h4 := parCacheAddr_add4_toNat e
  rw [ByteMem.read32_store32_disjoint hst (by omega) (by omega) (by omega)] at he
  rw [ByteMem.read32_store32_disjoint hst (by omega) (by omega) (by omega)]
  exact hinv e he hne

private theorem onStack_of_store_cache {spBase sp e v1 v2 : UInt32} {mem mem1 mem2 : ByteMem} {y : UInt32}
    (hspBase : 0x3B000000 ≤ spBase.toNat) (hspLim : sp.toNat ≤ 0x3C000000)
    (hs1 : mem.store32 (parCacheAddr e) v1 = some mem1)
    (hs2 : mem1.store32 (parCacheAddr e + 4) v2 = some mem2)
    (h : OnStack spBase sp mem y) :
    OnStack spBase sp mem2 y := by
  have ⟨heLo, heHi, _⟩ := parCacheAddr_bounds e
  have he4 := parCacheAddr_add4_toNat e
  obtain ⟨a, hlo, hhi, hal, hrd⟩ := h
  refine ⟨a, hlo, hhi, hal, ?_⟩
  rw [ByteMem.read32_store32_disjoint hs2 (by omega) (by omega) (by omega)]
  rw [ByteMem.read32_store32_disjoint hs1 (by omega) (by omega) (by omega)]
  exact hrd

private theorem cacheInv_of_memAgree {E : ExprGraph} {maxDecl : UInt32} {S : UInt32 → Prop}
    {m1 m2 : ByteMem} (hag : MemAgreeCacheAndStack m1 m2) (hinv : CacheInv E maxDecl S m1) :
    CacheInv E maxDecl S m2 := by
  intro e he hne
  have ⟨hlo, hhi, _⟩ := parCacheAddr_bounds e
  have h4 := parCacheAddr_add4_toNat e
  have ha0 : m1.read32 (parCacheAddr e) = m2.read32 (parCacheAddr e) :=
    hag (parCacheAddr e) (Or.inr (Or.inl ⟨hlo, by omega⟩))
  have ha4 : m1.read32 (parCacheAddr e + 4) = m2.read32 (parCacheAddr e + 4) :=
    hag (parCacheAddr e + 4) (Or.inr (Or.inl ⟨by omega, by omega⟩))
  rw [← ha0] at he; rw [← ha4]
  exact hinv e he hne

private theorem onStack_of_memAgree {spBase sp : UInt32} {m1 m2 : ByteMem} {y : UInt32}
    (hspBase : 0x3B000000 ≤ spBase.toNat) (hspLim : sp.toNat ≤ 0x3BFFFFF0)
    (hag : MemAgreeCacheAndStack m1 m2) (h : OnStack spBase sp m1 y) :
    OnStack spBase sp m2 y := by
  obtain ⟨a, hlo, hhi, hal, hrd⟩ := h
  have ha : m1.read32 a = m2.read32 a := hag a (Or.inr (Or.inr ⟨by omega, by omega⟩))
  exact ⟨a, hlo, hhi, hal, ha ▸ hrd⟩

/-- Inversion for `byteEvalInstrs` on `[.br d]`. -/
private theorem byteEvalInstrs_br_elim {env : ModuleEnv} {fuel d : Nat} {st : ByteState} {ctrl : Control} {st' : ByteState}
    (h : byteEvalInstrs env fuel [.br d] st = .ok ctrl st') : ctrl = .br d ∧ st' = st := by
  cases fuel with
  | zero => simp [byteEvalInstrs] at h
  | succ f =>
    cases f with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at h
    | succ _ => simp [byteEvalInstrs, byteEvalInstr] at h; exact ⟨h.1.symm, h.2.symm⟩

/-- Inversion for the child-push pattern via callee (`Proj` / `MData`):
    `[.localGet 3, .call getField, .call chk_spb_push, .i32Eqz, .ifElse .empty [.br 4] []] ++ rest`. -/
private theorem parPushChild_elim {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {getField : Nat} {childVal : UInt32}
    {fuel : Nat} {rest : List Instr} {st : ByteState} {ctrl : Control} {st' : ByteState}
    (hfield : ∀ f ctrl1 st1,
      byteEvalInstr env f (.call getField)
        { locals := st.locals, globals := st.globals, mem := st.mem, stack := [st.locals 3] } = .ok ctrl1 st1 →
      ctrl1 = .normal ∧ st1 = { locals := st.locals, globals := st.globals, mem := st.mem, stack := [childVal] })
    (hstk : st.stack = [])
    (h : byteEvalInstrs env fuel
      ([.localGet 3, .call getField, .call Deep.FuncId.chk_spb_push, .i32Eqz,
        .ifElse .empty [.br 4] []] ++ rest) st = .ok ctrl st') :
    ctrl = .br 3 ∨
    ∃ f2 mem', f2 ≤ fuel ∧
      (st.globals Deep.GlobalId.g_sp_b).toNat < 0x3BFFFFF0 ∧
      st.mem.store32 (st.globals Deep.GlobalId.g_sp_b) childVal = some mem' ∧
      byteEvalInstrs env f2 rest
        { locals := st.locals,
          globals := setAt st.globals Deep.GlobalId.g_sp_b (st.globals Deep.GlobalId.g_sp_b + 4),
          mem := mem', stack := [] } = .ok ctrl st' := by
  rcases st with ⟨locs, gls, mem, stk⟩; dsimp only at hstk; subst hstk
  have hs0 : ∀ f, byteEvalInstr env (f + 1) (.localGet 3) { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem, stack := [locs 3] } := fun _ => rfl
  obtain ⟨f1, rfl, h1⟩ := byteEvalInstrs_step hs0 h
  obtain ⟨f2, st1, hf2, hcF, h2⟩ := byteEvalInstrs_call_cons_elim h1
  obtain ⟨_, rfl⟩ := hfield f2 .normal st1 hcF
  obtain ⟨f3, st2, hf3, hcP, h3⟩ := byteEvalInstrs_call_cons_elim h2
  obtain ⟨_, hloc2, r, hstk2, hpush⟩ := eval_chk_spb_push_sound H hcP
  have hsEqz : ∀ f, byteEvalInstr env (f + 1) .i32Eqz st2 =
      .ok .normal { st2 with stack := [boolToU32 (r == 0)] } := by
    intro f; simp [byteEvalInstr, hstk2]
  obtain ⟨f4, rfl, h4⟩ := byteEvalInstrs_step hsEqz h3
  rcases byteEvalInstrs_ifEmpty_elim h4 with ⟨hr0, f5, hf5, hbr⟩ | ⟨hrne, f5, hf5, hcont⟩
  · rcases hbr with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
    · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc
    · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc
    · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc
    · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc; exact Or.inl rfl
  · have hrNe0 : r ≠ 0 := by
      intro h0; subst h0; exact absurd hrne (by decide)
    obtain ⟨hlt, hst, hgl2⟩ := hpush hrNe0
    right
    refine ⟨f5 + 1, st2.mem, by omega, hlt, hst, ?_⟩
    rw [← hloc2, ← hgl2]; exact hcont

/-- Inversion for the inlined Expr-arena field-load child-push pattern (`App`, `Lam`/`ForallE`, `LetE`):
    `[.localGet 4, .i32Load 2 off, .call chk_spb_push, .i32Eqz, .ifElse .empty [.br 4] []] ++ rest`. -/
private theorem parPushChildLoad_elim {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {off childVal : UInt32}
    {fuel : Nat} {rest : List Instr} {st : ByteState} {ctrl : Control} {st' : ByteState}
    (heff : effectiveAddr (st.locals 4) off = some (off + st.locals 4))
    (hrd : st.mem.read32 (off + st.locals 4) = childVal)
    (hstk : st.stack = [])
    (h : byteEvalInstrs env fuel
      ([.localGet 4, .i32Load 2 off, .call Deep.FuncId.chk_spb_push, .i32Eqz,
        .ifElse .empty [.br 4] []] ++ rest) st = .ok ctrl st') :
    ctrl = .br 3 ∨
    ∃ f2 mem', f2 ≤ fuel ∧
      (st.globals Deep.GlobalId.g_sp_b).toNat < 0x3BFFFFF0 ∧
      st.mem.store32 (st.globals Deep.GlobalId.g_sp_b) childVal = some mem' ∧
      byteEvalInstrs env f2 rest
        { locals := st.locals,
          globals := setAt st.globals Deep.GlobalId.g_sp_b (st.globals Deep.GlobalId.g_sp_b + 4),
          mem := mem', stack := [] } = .ok ctrl st' := by
  rcases st with ⟨locs, gls, mem, stk⟩; dsimp only at heff hrd hstk; subst hstk
  have hs0 : ∀ f, byteEvalInstr env (f + 1) (.localGet 4) { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem, stack := [locs 4] } := fun _ => rfl
  obtain ⟨f1, rfl, h1⟩ := byteEvalInstrs_step hs0 h
  cases hld : mem.load32 (off + locs 4) with
  | none =>
    exact False.elim (byteEvalInstrs_load32_none_absurd heff hld h1)
  | some v =>
    have hv : v = childVal := by
      unfold ByteMem.load32 at hld; split at hld <;> cases hld; exact hrd
    have hsLd : ∀ f, byteEvalInstr env (f + 1) (.i32Load 2 off)
        { locals := locs, globals := gls, mem := mem, stack := [locs 4] } =
        .ok .normal { locals := locs, globals := gls, mem := mem, stack := [childVal] } := by
      intro _; simp [byteEvalInstr, heff, hld, hv]
    obtain ⟨f2, hf2, h2⟩ := byteEvalInstrs_step hsLd h1
    obtain ⟨f3, st2, hf3, hcP, h3⟩ := byteEvalInstrs_call_cons_elim h2
    obtain ⟨_, hloc2, r, hstk2, hpush⟩ := eval_chk_spb_push_sound H hcP
    have hsEqz : ∀ f, byteEvalInstr env (f + 1) .i32Eqz st2 =
        .ok .normal { st2 with stack := [boolToU32 (r == 0)] } := by
      intro f; simp [byteEvalInstr, hstk2]
    obtain ⟨f4, hf4, h4⟩ := byteEvalInstrs_step hsEqz h3
    rcases byteEvalInstrs_ifEmpty_elim h4 with ⟨hr0, f5, hf5, hbr⟩ | ⟨hrne, f5, hf5, hcont⟩
    · rcases hbr with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
      · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc
      · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc
      · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc
      · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc; exact Or.inl rfl
    · have hrNe0 : r ≠ 0 := by
        intro h0; subst h0; exact absurd hrne (by decide)
      obtain ⟨hlt, hst, hgl2⟩ := hpush hrNe0
      right
      refine ⟨f5 + 1, st2.mem, by omega, hlt, hst, ?_⟩
      rw [← hloc2, ← hgl2]; exact hcont

/-- Inversion for the reusable declaration-ID bound check:
    `[.localGet dIdx, .i32Eqz, .localGet dIdx, .localGet 1, .i32GeU, .i32Or,
      .ifElse .empty [.i32Const 2, .localGet errIdx, .localGet 1, .call set_error, .br 4] []] ++ rest`. -/
private theorem parCheckDeclLt_elim {env : ModuleEnv}
    {dIdx errIdx fuel : Nat} {rest : List Instr} {st : ByteState} {ctrl : Control} {st' : ByteState}
    (hstk : st.stack = [])
    (h : byteEvalInstrs env fuel
      ([.localGet dIdx, .i32Eqz, .localGet dIdx, .localGet 1, .i32GeU, .i32Or,
        .ifElse .empty [.i32Const 2, .localGet errIdx, .localGet 1, .call Generated.FuncId.set_error, .br 4] []] ++ rest)
      st = .ok ctrl st') :
    ctrl = .br 3 ∨
    (0 < (st.locals dIdx).toNat ∧ (st.locals dIdx).toNat < (st.locals 1).toNat ∧
      ∃ f2, f2 ≤ fuel ∧ byteEvalInstrs env f2 rest st = .ok ctrl st') := by
  rcases st with ⟨locs, gls, mem, stk⟩; dsimp only at hstk; subst hstk
  let cond := boolToU32 (locs dIdx == 0) ||| boolToU32 (locs 1 ≤ locs dIdx)
  have hpre : byteEvalInstrs env 15
      [.localGet dIdx, .i32Eqz, .localGet dIdx, .localGet 1, .i32GeU, .i32Or]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem, stack := [cond] } := by
    simp [byteEvalInstrs, byteEvalInstr, cond]
  obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpre h
  rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨hc, f2, hf2, hfail⟩ | ⟨hc0, f2, hf2, hcont⟩
  · have hpreErr : byteEvalInstrs env 10 [.i32Const 2, .localGet errIdx, .localGet 1]
        { locals := locs, globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := locs, globals := gls, mem := mem, stack := [locs 1, locs errIdx, 2] } := by
      simp [byteEvalInstrs, byteEvalInstr]
    have hfailBr : ∀ {cb stb},
        byteEvalInstrs env f2 [.i32Const 2, .localGet errIdx, .localGet 1, .call Generated.FuncId.set_error, .br 4]
          { locals := locs, globals := gls, mem := mem, stack := [] } = .ok cb stb →
        cb = .br 4 := by
      intro cb stb hb
      obtain ⟨f3, _, h3⟩ := byteEvalInstrs_det_prefix hpreErr hb
      obtain ⟨f4, stE, _, _, h4⟩ := byteEvalInstrs_call_cons_elim h3
      exact (byteEvalInstrs_br_elim h4).1
    rcases hfail with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
    · exact absurd (hfailBr hb) (by decide)
    · exact absurd (hfailBr hb) (by decide)
    · exact absurd (hfailBr hb) (by decide)
    · have := hfailBr hb; cases this; exact Or.inl rfl
  · have hpos : 0 < (locs dIdx).toNat := by
      cases h0 : (locs dIdx == 0) with
      | true =>
        simp only [cond, h0, boolToU32, ↓reduceIte] at hc0
        cases hle : decide (locs 1 ≤ locs dIdx) <;> simp [hle] at hc0
      | false =>
        have hne : locs dIdx ≠ 0 := beq_eq_false_iff_ne.mp h0
        have : (locs dIdx).toNat ≠ 0 := fun hz => hne (by
          cases hloc : locs dIdx; congr; rw [hloc] at hz; exact BitVec.eq_of_toNat_eq hz)
        omega
    have hlt : (locs dIdx).toNat < (locs 1).toNat := by
      cases hle : decide (locs 1 ≤ locs dIdx) with
      | true =>
        simp only [cond, hle, boolToU32, ↓reduceIte] at hc0
        cases h0 : (locs dIdx == 0) <;> simp [h0] at hc0
      | false =>
        have hnotle : ¬(locs 1 ≤ locs dIdx) := of_decide_eq_false hle
        have : ¬((locs 1).toNat ≤ (locs dIdx).toNat) := fun h => hnotle (UInt32.le_iff_toNat_le.mpr h)
        omega
    exact Or.inr ⟨hpos, hlt, f2 + 1, by omega, hcont⟩

-- =============================================================================
-- 6. Loop Invariant & Soundness of `$par_expr_decls_lt` (569 bytes)
-- =============================================================================

/-- Pushing `v` onto Work Stack B preserves the Seg-0 bound on all stack entries. -/
private theorem onStack_push_seg0 {spBase sp v : UInt32} {mem mem' : ByteMem}
    (hle : spBase.toNat ≤ sp.toNat) (hlim : sp.toNat < 0x3BFFFFF0)
    (halign : (sp.toNat - spBase.toNat) % 4 = 0)
    (hst : mem.store32 sp v = some mem')
    (hold : ∀ y, OnStack spBase sp mem y → y.toNat < 0x015FFFF0)
    (hv : v.toNat < 0x015FFFF0) :
    ∀ y, OnStack spBase (sp + 4) mem' y → y.toNat < 0x015FFFF0 := by
  intro y ⟨a, hlo, hhi, hal, hrd⟩
  have hsp4 : (sp + 4).toNat = sp.toNat + 4 := by
    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
    rw [h4, Nat.mod_eq_of_lt (by omega)]
  by_cases ha : a.toNat < sp.toNat
  · have hrd0 : mem.read32 a = y := by
      rw [← ByteMem.read32_store32_disjoint hst (by omega) (by omega) (by omega)]; exact hrd
    exact hold y ⟨a, hlo, ha, hal, hrd0⟩
  · have haEq : a = sp := u32_eq_of_toNat_eq (by omega)
    rw [haEq, ByteMem.read32_store32_same hst (by omega)] at hrd
    subst hrd; exact hv

/-- Worklist + Monotonic DAG Cache loop invariant for `$par_expr_decls_lt` (606 bytes). -/
structure ParLoopInv (E : ExprGraph) (root maxDecl spBase : UInt32)
    (S : UInt32 → Prop) (st : ByteState) : Prop where
  spBase_ge   : 0x3B000000 ≤ spBase.toNat
  spBase_al   : spBase.toNat % 4 = 0
  spBase_le   : spBase.toNat ≤ (st.globals Deep.GlobalId.g_sp_b).toNat
  sp_le_lim   : (st.globals Deep.GlobalId.g_sp_b).toNat ≤ 0x3BFFFFF0
  sp_align    : ((st.globals Deep.GlobalId.g_sp_b).toNat - spBase.toNat) % 4 = 0
  loc_max     : st.locals 1 = maxDecl
  loc_spBase  : st.locals 2 = spBase
  loc_nat_d   : st.locals 9 ≠ 0xFFFFFFFF → st.locals 9 = E.envFind E.natName
  loc_str_d   : st.locals 10 ≠ 0xFFFFFFFF → st.locals 10 = E.envFind E.strName
  stk_empty   : st.stack = []
  expr_mem    : MemMatchesExprGraph E st.mem
  seg0_closed : ∀ x y, x.toNat < 0x015FFFF0 → ExprChild E x y → y.toNat < 0x015FFFF0
  stk_seg0    : ∀ y, OnStack spBase (st.globals Deep.GlobalId.g_sp_b) st.mem y → y.toNat < 0x015FFFF0
  cache_inv   : CacheInv E maxDecl S st.mem
  root_cov    : root = 0 ∨ OnStack spBase (st.globals Deep.GlobalId.g_sp_b) st.mem root ∨
                S root ∨ AllDeclsLt E maxDecl root
  s_node      : ∀ x, S x → x ≠ 0 → NodeDeclLt E maxDecl x
  s_closed    : ∀ x y, S x → ExprChild E x y →
                y = 0 ∨ OnStack spBase (st.globals Deep.GlobalId.g_sp_b) st.mem y ∨
                S y ∨ AllDeclsLt E maxDecl y

/-- Helper: when the work stack is empty (`g_sp_b ≤ spBase`), `ParLoopInv` immediately implies
    BOTH `AllDeclsLt E maxDecl root` AND `CacheValid E st.mem`! -/
private theorem parLoopInv_done {E : ExprGraph} {root maxDecl spBase : UInt32}
    {S : UInt32 → Prop} {st : ByteState}
    (hinv : ParLoopInv E root maxDecl spBase S st)
    (hempty : st.globals Deep.GlobalId.g_sp_b ≤ spBase) :
    AllDeclsLt E maxDecl root ∧ CacheValid E st.mem := by
  have hspEq : (st.globals Deep.GlobalId.g_sp_b).toNat = spBase.toNat := by
    have := UInt32.le_iff_toNat_le.mp hempty; have := hinv.spBase_le; omega
  have hnoStk : ∀ y, ¬ OnStack spBase (st.globals Deep.GlobalId.g_sp_b) st.mem y := by
    intro y ⟨a, hlo, hhi, _, _⟩; omega
  have hSall : ∀ x, S x → AllDeclsLt E maxDecl x :=
    allDeclsLt_of_closed hinv.s_node (fun x y hSx hxy => by
      rcases hinv.s_closed x y hSx hxy with rfl | hstk | hSy | hall
      · exact Or.inl rfl
      · exact absurd hstk (hnoStk y)
      · exact Or.inr (Or.inl hSy)
      · exact Or.inr (Or.inr hall))
  constructor
  · rcases hinv.root_cov with rfl | hstk | hS | hall
    · exact AllDeclsLt.zero E maxDecl
    · exact absurd hstk (hnoStk root)
    · exact hSall root hS
    · exact hall
  · intro e he hne
    rcases hinv.cache_inv e he hne with hall | ⟨hm, hSe⟩
    · exact hall
    · rw [hm]; exact hSall e hSe

/-- Helper to construct the updated `ParLoopInv` after processing a non-zero cache-miss node `e`
    whose `NodeDeclLt E maxDecl e` holds and whose children are all on stack. -/
private theorem mk_next_inv {E : ExprGraph} {root maxDecl spBase e : UInt32}
    {S : UInt32 → Prop} {st0 st1 : ByteState}
    (hinv : ParLoopInv E root maxDecl spBase S st0)
    (hpop_stk : ∀ y, OnStack spBase (st0.globals Deep.GlobalId.g_sp_b) st0.mem y →
        OnStack spBase (st1.globals Deep.GlobalId.g_sp_b) st1.mem y ∨ y = e)
    (hspBase_le : spBase.toNat ≤ (st1.globals Deep.GlobalId.g_sp_b).toNat)
    (hsp_le_lim : (st1.globals Deep.GlobalId.g_sp_b).toNat ≤ 0x3BFFFFF0)
    (hsp_align : ((st1.globals Deep.GlobalId.g_sp_b).toNat - spBase.toNat) % 4 = 0)
    (hloc1 : st1.locals 1 = maxDecl)
    (hloc2 : st1.locals 2 = spBase)
    (hloc9 : st1.locals 9 ≠ 0xFFFFFFFF → st1.locals 9 = E.envFind E.natName)
    (hloc10 : st1.locals 10 ≠ 0xFFFFFFFF → st1.locals 10 = E.envFind E.strName)
    (hstk : st1.stack = [])
    (hexpr : MemMatchesExprGraph E st1.mem)
    (hstkSeg0 : ∀ y, OnStack spBase (st1.globals Deep.GlobalId.g_sp_b) st1.mem y → y.toNat < 0x015FFFF0)
    (hcache : CacheInv E maxDecl (fun z => S z ∨ z = e) st1.mem)
    (henode : NodeDeclLt E maxDecl e)
    (hechild : ∀ y, ExprChild E e y → OnStack spBase (st1.globals Deep.GlobalId.g_sp_b) st1.mem y) :
    ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) st1 where
  spBase_ge := hinv.spBase_ge
  spBase_al := hinv.spBase_al
  spBase_le := hspBase_le
  sp_le_lim := hsp_le_lim
  sp_align := hsp_align
  loc_max := hloc1
  loc_spBase := hloc2
  loc_nat_d := hloc9
  loc_str_d := hloc10
  stk_empty := hstk
  expr_mem := hexpr
  seg0_closed := hinv.seg0_closed
  stk_seg0 := hstkSeg0
  cache_inv := hcache
  root_cov := by
    rcases hinv.root_cov with rfl | hst | hS | hall
    · exact Or.inl rfl
    · rcases hpop_stk root hst with hst1 | rfl
      · exact Or.inr (Or.inl hst1)
      · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
    · exact Or.inr (Or.inr (Or.inl (Or.inl hS)))
    · exact Or.inr (Or.inr (Or.inr hall))
  s_node := by
    intro x hx hne
    rcases hx with hSx | rfl
    · exact hinv.s_node x hSx hne
    · exact henode
  s_closed := by
    intro x y hx hxy
    rcases hx with hSx | rfl
    · rcases hinv.s_closed x y hSx hxy with rfl | hst | hSy | hall
      · exact Or.inl rfl
      · rcases hpop_stk y hst with hst1 | rfl
        · exact Or.inr (Or.inl hst1)
        · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inl (Or.inl hSy)))
      · exact Or.inr (Or.inr (Or.inr hall))
    · exact Or.inr (Or.inl (hechild y hxy))

private theorem MemAgreeCacheAndStack.symm {m1 m2 : ByteMem} (h : MemAgreeCacheAndStack m1 m2) :
    MemAgreeCacheAndStack m2 m1 := fun a ha => (h a ha).symm

private theorem MemAgreeCacheAndStack.refl (m : ByteMem) : MemAgreeCacheAndStack m m :=
  fun _ _ => rfl

set_option maxHeartbeats 1600000 in
/-- Helper for tags 8–11 (`LitNat`, `LitStr`, `Proj`, `MData`) + fallback `.br 0`. -/
private theorem par_loop_tags_8_11 {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {root maxDecl spBase e : UInt32} {S : UInt32 → Prop}
    {locs gls locs3 : Nat → UInt32} {mem mem2 : ByteMem} {f : Nat} {ctrl : Control} {st' : ByteState}
    (hinv : ParLoopInv E root maxDecl spBase S { locals := locs, globals := gls, mem := mem, stack := [] })
    (hltSp : spBase.toNat < (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp4 : (gls Deep.GlobalId.g_sp_b - 4).toNat = (gls Deep.GlobalId.g_sp_b).toNat - 4)
    (hl1 : locs3 1 = maxDecl) (hl2 : locs3 2 = spBase)
    (hl3 : locs3 3 = e) (hl6 : locs3 6 = E.tag e)
    (he0 : e ≠ 0) (heSeg0 : e.toNat < 0x015FFFF0)
    (hexpr2 : MemMatchesExprGraph E mem2)
    (hstkSeg0 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y → y.toNat < 0x015FFFF0)
    (hl9 : locs3 9 ≠ 0xFFFFFFFF → locs3 9 = E.envFind E.natName)
    (hl10 : locs3 10 ≠ 0xFFFFFFFF → locs3 10 = E.envFind E.strName)
    (hcache2 : CacheInv E maxDecl (fun z => S z ∨ z = e) mem2)
    (hpop2 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b) mem y →
        OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y ∨ y = e)
    (hnt3' : E.tag e ≠ 3) (hnt4' : E.tag e ≠ 4)
    (hnt56' : E.tag e ≠ 5 ∧ E.tag e ≠ 6) (hnt7' : E.tag e ≠ 7)
    (helse7 : byteEvalInstrs env f
      ((((parLoopTagLitNat ++ parLoopTagLitStr) ++ parLoopTagProj) ++ parLoopTagMData) ++ [.br 0])
      { locals := locs3, globals := setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b - 4),
        mem := mem2, stack := [] } = .ok ctrl st') :
    (ctrl = .br 1 ∧ AllDeclsLt E maxDecl root ∧ CacheValid E st'.mem ∧
      st'.locals 2 = spBase ∧ st'.stack = []) ∨
    (ctrl = .br 0 ∧ ∃ S', ParLoopInv E root maxDecl spBase S' st') ∨
    ctrl = .br 2 := by
  have hspBaseLe := hinv.spBase_le; have hspLim := hinv.sp_le_lim
  have hspAl := hinv.sp_align; have hspBaseGe := hinv.spBase_ge; have hspBaseAl := hinv.spBase_al
  dsimp only at hspBaseLe hspLim hspAl
  let sp := gls Deep.GlobalId.g_sp_b
  have hspEqG : sp = gls Deep.GlobalId.g_sp_b := rfl
  rw [← hspEqG] at hspBaseLe hspLim hspAl hltSp hsp4 hpop2 hstkSeg0 helse7
  let gls1 := setAt gls Deep.GlobalId.g_sp_b (sp - 4)
  let tag := E.tag e
  change byteEvalInstrs env f
    ((((parLoopTagLitNat ++ parLoopTagLitStr) ++ parLoopTagProj) ++ parLoopTagMData) ++ [.br 0])
    { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok ctrl st' at helse7
  have hpreT8 : byteEvalInstrs env 10 [.localGet 6, .i32Const 8, .i32Eq]
      { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
      .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 8)] } := by
    simp [byteEvalInstrs, byteEvalInstr, hl6, tag]
  obtain ⟨f19, _, h19⟩ := byteEvalInstrs_det_prefix hpreT8 helse7
  rcases byteEvalInstrs_ifEmpty_elim h19 with ⟨ht8, f20, _, hthen8⟩ | ⟨hnt8, f20, _, helse8⟩
  · have htag8 : E.tag e = 8 := beq_iff_eq.mp (by cases hb : (tag == 8) <;> simp [hb, boolToU32] at ht8; rfl)
    have hbody8 : ∀ {cb stb},
        byteEvalInstrs env f20 [
          .localGet 9, .i32Const 0xFFFFFFFF, .i32Eq,
          .ifElse .empty [
            .i32Const 0, .i32Const 0x0074614E, .i32Const 0, .i32Const 3,
            .call Deep.FuncId.chk_mk_name_u32x2, .localSet 7,
            .localGet 7, .call Deep.FuncId.env_find, .localSet 9
          ] [],
          .localGet 9, .i32Eqz, .localGet 9, .localGet 1, .i32GeU, .i32Or,
          .ifElse .empty [.i32Const 2, .localGet 3, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
          .br 1
        ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
        cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
      intro cb stb hb
      have hpreN : byteEvalInstrs env 10 [.localGet 9, .i32Const 0xFFFFFFFF, .i32Eq]
          { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
          .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (locs3 9 == 0xFFFFFFFF)] } := by
        simp [byteEvalInstrs, byteEvalInstr]
      obtain ⟨fa1, _, ha1⟩ := byteEvalInstrs_det_prefix hpreN hb
      have hafterNat : ∀ {fK} {stK : ByteState},
          stK.stack = [] →
          stK.globals Deep.GlobalId.g_sp_b = sp - 4 →
          stK.locals 1 = maxDecl → stK.locals 2 = spBase →
          stK.locals 9 = E.envFind E.natName →
          (stK.locals 10 ≠ 0xFFFFFFFF → stK.locals 10 = E.envFind E.strName) →
          MemAgreeCacheAndStack mem2 stK.mem →
          byteEvalInstrs env fK [
            .localGet 9, .i32Eqz, .localGet 9, .localGet 1, .i32GeU, .i32Or,
            .ifElse .empty [.i32Const 2, .localGet 3, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
            .br 1
          ] stK = .ok cb stb →
          cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
        intro fK stK hsk hgk hl1k hl2k hl9k hl10k hag hchk
        rcases parCheckDeclLt_elim (dIdx := 9) (errIdx := 3) hsk hchk with rfl | ⟨hpos, hlt, fK2, _, hbr1⟩
        · exact Or.inl rfl
        · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_br_elim hbr1
          rw [hl9k] at hpos hlt; rw [hl1k] at hlt
          right; refine ⟨rfl, ?_⟩
          exact mk_next_inv hinv
            (fun y hy => by
              rcases hpop2 y hy with hy1 | rfl
              · exact Or.inl (by rw [hgk]; exact onStack_of_memAgree hspBaseGe (by omega) hag hy1)
              · exact Or.inr rfl)
            (by rw [hgk]; omega) (by rw [hgk]; omega) (by rw [hgk]; omega)
            hl1k hl2k (fun _ => hl9k) hl10k hsk (memMatchesExprGraph_of_memAgree hag hexpr2) (fun y hy => hstkSeg0 y (onStack_of_memAgree hspBaseGe (by omega) hag.symm (by rwa [hgk] at hy))) (cacheInv_of_memAgree hag hcache2)
            ⟨(fun ht => by rw [htag8] at ht; cases ht), fun _ => ⟨hpos, hlt⟩, (fun ht => by rw [htag8] at ht; cases ht), (fun ht => by rw [htag8] at ht; cases ht)⟩
            (fun y hxy => by unfold ExprChild at hxy; simp [htag8] at hxy)
      rcases byteEvalInstrs_ifEmpty_elim ha1 with ⟨hinit, fa2, _, hmk⟩ | ⟨hnoinit, fa2, _, hskip⟩
      · have hpreMk : byteEvalInstrs env 12 [.i32Const 0, .i32Const 0x0074614E, .i32Const 0, .i32Const 3]
            { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
            .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [3, 0, 0x0074614E, 0] } := rfl
        have hmkRun : ∀ {cm stm},
            byteEvalInstrs env fa2 [
              .i32Const 0, .i32Const 0x0074614E, .i32Const 0, .i32Const 3,
              .call Deep.FuncId.chk_mk_name_u32x2, .localSet 7,
              .localGet 7, .call Deep.FuncId.env_find, .localSet 9
            ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cm stm →
            cm = .normal ∧ stm.stack = [] ∧ stm.globals Deep.GlobalId.g_sp_b = sp - 4 ∧
            stm.locals 1 = maxDecl ∧ stm.locals 2 = spBase ∧
            stm.locals 9 = E.envFind E.natName ∧
            (stm.locals 10 ≠ 0xFFFFFFFF → stm.locals 10 = E.envFind E.strName) ∧
            MemAgreeCacheAndStack mem2 stm.mem := by
          intro cm stm hm
          obtain ⟨fm1, _, hm1⟩ := byteEvalInstrs_det_prefix hpreMk hm
          obtain ⟨fm2, stNm, _, hcNm, hm2⟩ := byteEvalInstrs_call_cons_elim hm1
          obtain ⟨_, hlnm, hsnm, hgnm, hagnm⟩ := H.h_mk_name_nat fm2 locs3 gls1 mem2 [] .normal stNm hcNm
          let locs4 := setAt locs3 7 E.natName
          have hpreEnv : byteEvalInstrs env 10 [.localSet 7, .localGet 7] stNm =
              .ok .normal { stNm with locals := locs4, stack := [E.natName] } := by
            rcases stNm with ⟨ln, gn, mn, sn⟩; dsimp only at hlnm hsnm; subst hlnm; subst hsnm
            simp [byteEvalInstrs, byteEvalInstr, locs4, setAt]
          obtain ⟨fm3, _, hm3⟩ := byteEvalInstrs_det_prefix hpreEnv hm2
          obtain ⟨fm4, stEnv, _, hcEnv, hm4⟩ := byteEvalInstrs_call_cons_elim hm3
          obtain ⟨_, rfl⟩ := H.h_env_find fm4 locs4 stNm.globals stNm.mem E.natName [] .normal stEnv hcEnv
          have hdet9 : byteEvalInstrs env 5 [.localSet 9]
              { locals := locs4, globals := stNm.globals, mem := stNm.mem, stack := [E.envFind E.natName] } =
              .ok .normal { locals := setAt locs4 9 (E.envFind E.natName), globals := stNm.globals,
                            mem := stNm.mem, stack := [] } := rfl
          obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hm4 hdet9
          refine ⟨rfl, rfl, by rw [hgnm]; simp [gls1, setAt],
            by simp [locs4, setAt, hl1],
            by simp [locs4, setAt, hl2],
            by simp [setAt],
            by simp [locs4, setAt]; exact hl10, hagnm⟩
        rcases hmk with ⟨stm, hm | hm, hrest⟩ | ⟨rfl, hm⟩ | ⟨_, rfl, hm⟩
        · obtain ⟨_, hsk, hgk, hl1k, hl2k, hl9k, hl10k, hag⟩ := hmkRun hm
          exact hafterNat hsk hgk hl1k hl2k hl9k hl10k hag hrest
        · obtain ⟨hc, _⟩ := hmkRun hm; cases hc
        · obtain ⟨hc, _⟩ := hmkRun hm; cases hc
        · obtain ⟨hc, _⟩ := hmkRun hm; cases hc
      · have hneFF : locs3 9 ≠ 0xFFFFFFFF := beq_eq_false_iff_ne.mp (by
          cases hb : (locs3 9 == 0xFFFFFFFF) <;> simp [hb, boolToU32] at hnoinit; rfl)
        have hnatEq : locs3 9 = E.envFind E.natName := hl9 hneFF
        exact hafterNat (stK := { locals := locs3, globals := gls1, mem := mem2, stack := [] })
          rfl (by simp [gls1, setAt]) hl1 hl2 hnatEq hl10
          (MemAgreeCacheAndStack.refl mem2) hskip
    rcases hthen8 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
    · rcases hbody8 hb with hc | ⟨hc, _⟩ <;> cases hc
    · rcases hbody8 hb with hc | ⟨hc, _⟩ <;> cases hc
    · rcases hbody8 hb with hc | ⟨hc, _⟩ <;> cases hc
    · rcases hbody8 hb with hc | ⟨hc, hinv'⟩
      · cases hc; exact Or.inr (Or.inr rfl)
      · cases hc; exact Or.inr (Or.inl ⟨rfl, _, hinv'⟩)
  · -- Not tag 8 -> Tag 9: LitStr
    have hnt8' : E.tag e ≠ 8 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 8) <;> simp [hb, boolToU32] at hnt8; rfl)
    have hpreT9 : byteEvalInstrs env 10 [.localGet 6, .i32Const 9, .i32Eq]
        { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
        .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 9)] } := by
      simp [byteEvalInstrs, byteEvalInstr, hl6, tag]
    obtain ⟨f21, _, h21⟩ := byteEvalInstrs_det_prefix hpreT9 helse8
    rcases byteEvalInstrs_ifEmpty_elim h21 with ⟨ht9, f22, _, hthen9⟩ | ⟨hnt9, f22, _, helse9⟩
    · have htag9 : E.tag e = 9 := beq_iff_eq.mp (by cases hb : (tag == 9) <;> simp [hb, boolToU32] at ht9; rfl)
      have hbody9 : ∀ {cb stb},
          byteEvalInstrs env f22 [
            .localGet 10, .i32Const 0xFFFFFFFF, .i32Eq,
            .ifElse .empty [
              .i32Const 0, .i32Const 0x69727453, .i32Const 0x0000676E, .i32Const 6,
              .call Deep.FuncId.chk_mk_name_u32x2, .localSet 7,
              .localGet 7, .call Deep.FuncId.env_find, .localSet 10
            ] [],
            .localGet 10, .i32Eqz, .localGet 10, .localGet 1, .i32GeU, .i32Or,
            .ifElse .empty [.i32Const 2, .localGet 3, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
            .br 1
          ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
          cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
        intro cb stb hb
        have hpreS : byteEvalInstrs env 10 [.localGet 10, .i32Const 0xFFFFFFFF, .i32Eq]
            { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
            .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (locs3 10 == 0xFFFFFFFF)] } := by
          simp [byteEvalInstrs, byteEvalInstr]
        obtain ⟨fa1, _, ha1⟩ := byteEvalInstrs_det_prefix hpreS hb
        have hafterStr : ∀ {fK} {stK : ByteState},
            stK.stack = [] →
            stK.globals Deep.GlobalId.g_sp_b = sp - 4 →
            stK.locals 1 = maxDecl → stK.locals 2 = spBase →
            (stK.locals 9 ≠ 0xFFFFFFFF → stK.locals 9 = E.envFind E.natName) →
            stK.locals 10 = E.envFind E.strName →
            MemAgreeCacheAndStack mem2 stK.mem →
            byteEvalInstrs env fK [
              .localGet 10, .i32Eqz, .localGet 10, .localGet 1, .i32GeU, .i32Or,
              .ifElse .empty [.i32Const 2, .localGet 3, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
              .br 1
            ] stK = .ok cb stb →
            cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
          intro fK stK hsk hgk hl1k hl2k hl9k hl10k hag hchk
          rcases parCheckDeclLt_elim (dIdx := 10) (errIdx := 3) hsk hchk with rfl | ⟨hpos, hlt, fK2, _, hbr1⟩
          · exact Or.inl rfl
          · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_br_elim hbr1
            rw [hl10k] at hpos hlt; rw [hl1k] at hlt
            right; refine ⟨rfl, ?_⟩
            exact mk_next_inv hinv
              (fun y hy => by
                rcases hpop2 y hy with hy1 | rfl
                · exact Or.inl (by rw [hgk]; exact onStack_of_memAgree hspBaseGe (by omega) hag hy1)
                · exact Or.inr rfl)
              (by rw [hgk]; omega) (by rw [hgk]; omega) (by rw [hgk]; omega)
              hl1k hl2k hl9k (fun _ => hl10k) hsk (memMatchesExprGraph_of_memAgree hag hexpr2) (fun y hy => hstkSeg0 y (onStack_of_memAgree hspBaseGe (by omega) hag.symm (by rwa [hgk] at hy))) (cacheInv_of_memAgree hag hcache2)
              ⟨(fun ht => by rw [htag9] at ht; cases ht), (fun ht => by rw [htag9] at ht; cases ht), fun _ => ⟨hpos, hlt⟩, (fun ht => by rw [htag9] at ht; cases ht)⟩
              (fun y hxy => by unfold ExprChild at hxy; simp [htag9] at hxy)
        rcases byteEvalInstrs_ifEmpty_elim ha1 with ⟨hinit, fa2, _, hmk⟩ | ⟨hnoinit, fa2, _, hskip⟩
        · have hpreMk : byteEvalInstrs env 12 [.i32Const 0, .i32Const 0x69727453, .i32Const 0x0000676E, .i32Const 6]
              { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
              .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [6, 0x0000676E, 0x69727453, 0] } := rfl
          have hmkRun : ∀ {cm stm},
              byteEvalInstrs env fa2 [
                .i32Const 0, .i32Const 0x69727453, .i32Const 0x0000676E, .i32Const 6,
                .call Deep.FuncId.chk_mk_name_u32x2, .localSet 7,
                .localGet 7, .call Deep.FuncId.env_find, .localSet 10
              ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cm stm →
              cm = .normal ∧ stm.stack = [] ∧ stm.globals Deep.GlobalId.g_sp_b = sp - 4 ∧
              stm.locals 1 = maxDecl ∧ stm.locals 2 = spBase ∧
              (stm.locals 9 ≠ 0xFFFFFFFF → stm.locals 9 = E.envFind E.natName) ∧
              stm.locals 10 = E.envFind E.strName ∧
              MemAgreeCacheAndStack mem2 stm.mem := by
            intro cm stm hm
            obtain ⟨fm1, _, hm1⟩ := byteEvalInstrs_det_prefix hpreMk hm
            obtain ⟨fm2, stNm, _, hcNm, hm2⟩ := byteEvalInstrs_call_cons_elim hm1
            obtain ⟨_, hlnm, hsnm, hgnm, hagnm⟩ := H.h_mk_name_str fm2 locs3 gls1 mem2 [] .normal stNm hcNm
            let locs4 := setAt locs3 7 E.strName
            have hpreEnv : byteEvalInstrs env 10 [.localSet 7, .localGet 7] stNm =
                .ok .normal { stNm with locals := locs4, stack := [E.strName] } := by
              rcases stNm with ⟨ln, gn, mn, sn⟩; dsimp only at hlnm hsnm; subst hlnm; subst hsnm
              simp [byteEvalInstrs, byteEvalInstr, locs4, setAt]
            obtain ⟨fm3, _, hm3⟩ := byteEvalInstrs_det_prefix hpreEnv hm2
            obtain ⟨fm4, stEnv, _, hcEnv, hm4⟩ := byteEvalInstrs_call_cons_elim hm3
            obtain ⟨_, rfl⟩ := H.h_env_find fm4 locs4 stNm.globals stNm.mem E.strName [] .normal stEnv hcEnv
            have hdet10 : byteEvalInstrs env 5 [.localSet 10]
                { locals := locs4, globals := stNm.globals, mem := stNm.mem, stack := [E.envFind E.strName] } =
                .ok .normal { locals := setAt locs4 10 (E.envFind E.strName), globals := stNm.globals,
                              mem := stNm.mem, stack := [] } := rfl
            obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hm4 hdet10
            refine ⟨rfl, rfl, by rw [hgnm]; simp [gls1, setAt],
              by simp [locs4, setAt, hl1],
              by simp [locs4, setAt, hl2],
              by simp [locs4, setAt]; exact hl9,
              by simp [setAt], hagnm⟩
          rcases hmk with ⟨stm, hm | hm, hrest⟩ | ⟨rfl, hm⟩ | ⟨_, rfl, hm⟩
          · obtain ⟨_, hsk, hgk, hl1k, hl2k, hl9k, hl10k, hag⟩ := hmkRun hm
            exact hafterStr hsk hgk hl1k hl2k hl9k hl10k hag hrest
          · obtain ⟨hc, _⟩ := hmkRun hm; cases hc
          · obtain ⟨hc, _⟩ := hmkRun hm; cases hc
          · obtain ⟨hc, _⟩ := hmkRun hm; cases hc
        · have hneFF : locs3 10 ≠ 0xFFFFFFFF := beq_eq_false_iff_ne.mp (by
            cases hb : (locs3 10 == 0xFFFFFFFF) <;> simp [hb, boolToU32] at hnoinit; rfl)
          have hstrEq : locs3 10 = E.envFind E.strName := hl10 hneFF
          exact hafterStr (stK := { locals := locs3, globals := gls1, mem := mem2, stack := [] })
            rfl (by simp [gls1, setAt]) hl1 hl2 hl9 hstrEq
            (MemAgreeCacheAndStack.refl mem2) hskip
      rcases hthen9 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
      · rcases hbody9 hb with hc | ⟨hc, _⟩ <;> cases hc
      · rcases hbody9 hb with hc | ⟨hc, _⟩ <;> cases hc
      · rcases hbody9 hb with hc | ⟨hc, _⟩ <;> cases hc
      · rcases hbody9 hb with hc | ⟨hc, hinv'⟩
        · cases hc; exact Or.inr (Or.inr rfl)
        · cases hc; exact Or.inr (Or.inl ⟨rfl, _, hinv'⟩)
    · -- Not tag 9 -> Tag 10: Proj
      have hnt9' : E.tag e ≠ 9 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 9) <;> simp [hb, boolToU32] at hnt9; rfl)
      have hpreT10 : byteEvalInstrs env 10 [.localGet 6, .i32Const 10, .i32Eq]
          { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
          .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 10)] } := by
        simp [byteEvalInstrs, byteEvalInstr, hl6, tag]
      obtain ⟨f23, _, h23⟩ := byteEvalInstrs_det_prefix hpreT10 helse9
      rcases byteEvalInstrs_ifEmpty_elim h23 with ⟨ht10, f24, _, hthen10⟩ | ⟨hnt10, f24, _, helse10⟩
      · have htag10 : E.tag e = 10 := beq_iff_eq.mp (by cases hb : (tag == 10) <;> simp [hb, boolToU32] at ht10; rfl)
        have hbody10 : ∀ {cb stb},
            byteEvalInstrs env f24 [
              .localGet 3, .call Deep.FuncId.chk_expr_a, .localSet 7,
              .localGet 7, .call Deep.FuncId.env_find, .localSet 8,
              .localGet 8, .i32Eqz, .localGet 8, .localGet 1, .i32GeU, .i32Or,
              .ifElse .empty [.i32Const 2, .localGet 7, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
              .localGet 3, .call Deep.FuncId.chk_expr_c, .call Deep.FuncId.chk_spb_push, .i32Eqz,
              .ifElse .empty [.br 4] [], .br 1
            ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
            cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
          intro cb stb hb
          have hsA : ∀ f, byteEvalInstr env (f + 1) (.localGet 3) { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
              .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [e] } := by
            intro f; simp [byteEvalInstr, hl3]
          obtain ⟨fa1, _, ha1⟩ := byteEvalInstrs_step hsA hb
          obtain ⟨fa2, stA, _, hcA, ha2⟩ := byteEvalInstrs_call_cons_elim ha1
          obtain ⟨_, rfl⟩ := H.eval_chk_expr_a hexpr2 heSeg0 hcA
          let locs4 := setAt locs3 7 (E.a e)
          have hpreF : byteEvalInstrs env 10 [.localSet 7, .localGet 7]
              { locals := locs3, globals := gls1, mem := mem2, stack := [E.a e] } =
              .ok .normal { locals := locs4, globals := gls1, mem := mem2, stack := [E.a e] } := by
            simp [byteEvalInstrs, byteEvalInstr, locs4, setAt]
          obtain ⟨fa3, _, ha3⟩ := byteEvalInstrs_det_prefix hpreF ha2
          obtain ⟨fa4, stD, _, hcD, ha4⟩ := byteEvalInstrs_call_cons_elim ha3
          obtain ⟨_, rfl⟩ := H.h_env_find fa4 locs4 gls1 mem2 (E.a e) [] .normal stD hcD
          let locs5 := setAt locs4 8 (E.envFind (E.a e))
          have hs8 : ∀ f, byteEvalInstr env (f + 1) (.localSet 8)
              { locals := locs4, globals := gls1, mem := mem2, stack := [E.envFind (E.a e)] } =
              .ok .normal { locals := locs5, globals := gls1, mem := mem2, stack := [] } := fun _ => rfl
          obtain ⟨fa5, _, ha5⟩ := byteEvalInstrs_step hs8 ha4
          rcases parCheckDeclLt_elim (dIdx := 8) (errIdx := 7) rfl ha5 with rfl | ⟨hpos, hlt, fa6, _, hpushC⟩
          · exact Or.inl rfl
          · rcases parPushChild_elim H (childVal := E.c e) (fun _ _ _ hc => by dsimp only at hc; rw [show locs5 3 = e by simp [locs5, locs4, setAt, hl3]] at hc; exact H.eval_chk_expr_c hexpr2 heSeg0 hc) rfl hpushC with rfl | ⟨fa7, memA, _, hltA, hstA, hbr1⟩
            · exact Or.inl rfl
            · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_br_elim hbr1
              right; refine ⟨rfl, ?_⟩
              have hl8 : locs5 8 = E.envFind (E.a e) := by simp [locs5, setAt]
              have hl1 : locs5 1 = maxDecl := by simp [locs5, locs4, setAt, hl1]
              dsimp only at hpos hlt; rw [hl8] at hpos hlt; rw [hl1] at hlt
              have hle1 : spBase.toNat ≤ (sp - 4).toNat := by omega
              have hglA : gls1 Deep.GlobalId.g_sp_b = sp - 4 := by simp [gls1, setAt]
              have heLoc : locs5 3 = e := by simp [locs5, locs4, setAt, hl3]
              dsimp only at hltA hstA; rw [hglA] at hltA hstA
              have hsp1_4 : ((sp - 4) + 4).toNat = (sp - 4).toNat + 4 := by
                rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                rw [h4, Nat.mod_eq_of_lt (by omega)]
              have hcacheA := cacheInv_of_store_spb (by omega) hltA hstA hcache2
              exact mk_next_inv hinv
                (fun y hy => by
                  rcases hpop2 y hy with hy1 | rfl
                  · left; simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                    exact onStack_push_old hle1 hltA (by omega) hstA hy1
                  · exact Or.inr rfl)
                (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
                (by simp [gls1, setAt]; omega)
                hl1 (by simp [locs5, locs4, setAt, hl2])
                (by simp [locs5, locs4, setAt]; exact hl9)
                (by simp [locs5, locs4, setAt]; exact hl10)
                rfl (memMatchesExprGraph_of_store_spb (by omega) hltA hstA hexpr2)
                (by simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]; exact onStack_push_seg0 hle1 hltA (by omega) hstA hstkSeg0 (hinv.seg0_closed e (E.c e) heSeg0 ⟨he0, Or.inr (Or.inr (Or.inr (Or.inl ⟨htag10, rfl⟩)))⟩))
                hcacheA
                ⟨(fun ht => by rw [htag10] at ht; cases ht), (fun ht => by rw [htag10] at ht; cases ht),
                 (fun ht => by rw [htag10] at ht; cases ht), fun _ => ⟨hpos, hlt⟩⟩
                (fun y hxy => by
                  simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                  rcases hxy with ⟨_, ⟨h4, _⟩ | ⟨h56, _⟩ | ⟨h7, _⟩ | ⟨_, rfl⟩ | ⟨h11, _⟩⟩
                  · rw [htag10] at h4; cases h4
                  · rcases h56 with h | h <;> rw [htag10] at h <;> cases h
                  · rw [htag10] at h7; cases h7
                  · exact onStack_push_new hle1 hltA (by omega) hstA
                  · rw [htag10] at h11; cases h11)
        rcases hthen10 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
        · rcases hbody10 hb with hc | ⟨hc, _⟩ <;> cases hc
        · rcases hbody10 hb with hc | ⟨hc, _⟩ <;> cases hc
        · rcases hbody10 hb with hc | ⟨hc, _⟩ <;> cases hc
        · rcases hbody10 hb with hc | ⟨hc, hinv'⟩
          · cases hc; exact Or.inr (Or.inr rfl)
          · cases hc; exact Or.inr (Or.inl ⟨rfl, _, hinv'⟩)
      · -- Not tag 10 -> Tag 11: MData, else fallthrough `.br 0`
        have hnt10' : E.tag e ≠ 10 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 10) <;> simp [hb, boolToU32] at hnt10; rfl)
        have hpreT11 : byteEvalInstrs env 10 [.localGet 6, .i32Const 11, .i32Eq]
            { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
            .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 11)] } := by
          simp [byteEvalInstrs, byteEvalInstr, hl6, tag]
        obtain ⟨f25, _, h25⟩ := byteEvalInstrs_det_prefix hpreT11 helse10
        rcases byteEvalInstrs_ifEmpty_elim h25 with ⟨ht11, f26, _, hthen11⟩ | ⟨hnt11, f26, _, helse11⟩
        · have htag11 : E.tag e = 11 := beq_iff_eq.mp (by cases hb : (tag == 11) <;> simp [hb, boolToU32] at ht11; rfl)
          have hbody11 : ∀ {cb stb},
              byteEvalInstrs env f26 [
                .localGet 3, .call Deep.FuncId.chk_expr_a, .call Deep.FuncId.chk_spb_push, .i32Eqz,
                .ifElse .empty [.br 4] [], .br 1
              ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
              cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
            intro cb stb hb
            rcases parPushChild_elim H (childVal := E.a e) (fun _ _ _ hc => by dsimp only at hc; rw [hl3] at hc; exact H.eval_chk_expr_a hexpr2 heSeg0 hc) rfl hb with rfl | ⟨fa1, memA, _, hltA, hstA, hbr1⟩
            · exact Or.inl rfl
            · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_br_elim hbr1
              right; refine ⟨rfl, ?_⟩
              have hle1 : spBase.toNat ≤ (sp - 4).toNat := by omega
              have hglA : gls1 Deep.GlobalId.g_sp_b = sp - 4 := by simp [gls1, setAt]
              have heLoc : locs3 3 = e := by exact hl3
              dsimp only at hltA hstA; rw [hglA] at hltA hstA
              have hsp1_4 : ((sp - 4) + 4).toNat = (sp - 4).toNat + 4 := by
                rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                rw [h4, Nat.mod_eq_of_lt (by omega)]
              have hcacheA := cacheInv_of_store_spb (by omega) hltA hstA hcache2
              exact mk_next_inv hinv
                (fun y hy => by
                  rcases hpop2 y hy with hy1 | rfl
                  · left; simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                    exact onStack_push_old hle1 hltA (by omega) hstA hy1
                  · exact Or.inr rfl)
                (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
                (by simp [gls1, setAt]; omega)
                (by exact hl1)
                (by exact hl2)
                (by exact hl9)
                (by exact hl10)
                rfl (memMatchesExprGraph_of_store_spb (by omega) hltA hstA hexpr2)
                (by simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]; exact onStack_push_seg0 hle1 hltA (by omega) hstA hstkSeg0 (hinv.seg0_closed e (E.a e) heSeg0 ⟨he0, Or.inr (Or.inr (Or.inr (Or.inr ⟨htag11, rfl⟩)))⟩))
                hcacheA
                ⟨(fun ht => by rw [htag11] at ht; cases ht), (fun ht => by rw [htag11] at ht; cases ht),
                 (fun ht => by rw [htag11] at ht; cases ht), (fun ht => by rw [htag11] at ht; cases ht)⟩
                (fun y hxy => by
                  simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                  rcases hxy with ⟨_, ⟨h4, _⟩ | ⟨h56, _⟩ | ⟨h7, _⟩ | ⟨h10, _⟩ | ⟨_, rfl⟩⟩
                  · rw [htag11] at h4; cases h4
                  · rcases h56 with h | h <;> rw [htag11] at h <;> cases h
                  · rw [htag11] at h7; cases h7
                  · rw [htag11] at h10; cases h10
                  · exact onStack_push_new hle1 hltA (by omega) hstA)
          rcases hthen11 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
          · rcases hbody11 hb with hc | ⟨hc, _⟩ <;> cases hc
          · rcases hbody11 hb with hc | ⟨hc, _⟩ <;> cases hc
          · rcases hbody11 hb with hc | ⟨hc, _⟩ <;> cases hc
          · rcases hbody11 hb with hc | ⟨hc, hinv'⟩
            · cases hc; exact Or.inr (Or.inr rfl)
            · cases hc; exact Or.inr (Or.inl ⟨rfl, _, hinv'⟩)
        · -- Other tags (BVar=0, FVar=1, Sort=2, etc.): fallthrough `.br 0`!
          have hnt11' : E.tag e ≠ 11 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 11) <;> simp [hb, boolToU32] at hnt11; rfl)
          obtain ⟨rfl, rfl⟩ := byteEvalInstrs_br_elim helse11
          right; left; refine ⟨rfl, fun z => S z ∨ z = e, ?_⟩
          exact mk_next_inv hinv (by simp [gls1, setAt]; exact hpop2)
            (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
            (by simp [gls1, setAt]; omega)
            (by exact hl1)
            (by exact hl2)
            (by exact hl9)
            (by exact hl10)
            rfl hexpr2 (by simpa [gls1, setAt] using hstkSeg0) hcache2
            ⟨fun ht => absurd ht hnt3', fun ht => absurd ht hnt8',
             fun ht => absurd ht hnt9', fun ht => absurd ht hnt10'⟩
            (fun y hxy => by
              rcases hxy with ⟨_, ⟨h4, _⟩ | ⟨h56, _⟩ | ⟨h7, _⟩ | ⟨h10, _⟩ | ⟨h11, _⟩⟩
              · exact absurd h4 hnt4'
              · rcases h56 with h5 | h6
                · exact absurd h5 hnt56'.1
                · exact absurd h6 hnt56'.2
              · exact absurd h7 hnt7'
              · exact absurd h10 hnt10'
              · exact absurd h11 hnt11')


/-- Helper for `effectiveAddr (e <<< 5) base` on Expr Arena Seg 0 (`e < 0x015FFFF0`). -/
private theorem eff_exprSeg0 {e base : UInt32} (he : e.toNat < 0x015FFFF0)
    (hlo : 0x06800000 ≤ base.toNat) (hhi : base.toNat ≤ 0x06800010) :
    effectiveAddr (e <<< (5 &&& 31)) base = some (base + (e <<< (5 &&& 31))) := by
  have hb := exprSeg0_addr_bounds he hlo hhi
  unfold effectiveAddr
  simp only [hb.2.1, ↓reduceIte]

/-- Helper for tags 4, 3, 5/6, 7 (`App`, `Const`, `Lam`/`ForallE`, `LetE`), delegating tags 8–11 to `par_loop_tags_8_11`. -/
private theorem par_loop_tags_3_7 {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {root maxDecl spBase e : UInt32} {S : UInt32 → Prop}
    {locs gls locs3 : Nat → UInt32} {mem mem2 : ByteMem} {f : Nat} {ctrl : Control} {st' : ByteState}
    (hinv : ParLoopInv E root maxDecl spBase S { locals := locs, globals := gls, mem := mem, stack := [] })
    (hltSp : spBase.toNat < (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp4 : (gls Deep.GlobalId.g_sp_b - 4).toNat = (gls Deep.GlobalId.g_sp_b).toNat - 4)
    (hl1 : locs3 1 = maxDecl) (hl2 : locs3 2 = spBase)
    (hl3 : locs3 3 = e) (hl4 : locs3 4 = e <<< (5 &&& 31)) (hl6 : locs3 6 = E.tag e)
    (hl9 : locs3 9 ≠ 0xFFFFFFFF → locs3 9 = E.envFind E.natName)
    (hl10 : locs3 10 ≠ 0xFFFFFFFF → locs3 10 = E.envFind E.strName)
    (he0 : e ≠ 0) (heSeg0 : e.toNat < 0x015FFFF0)
    (hexpr2 : MemMatchesExprGraph E mem2)
    (hstkSeg0 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y → y.toNat < 0x015FFFF0)
    (hcache2 : CacheInv E maxDecl (fun z => S z ∨ z = e) mem2)
    (hpop2 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b) mem y →
        OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y ∨ y = e)
    (h10 : byteEvalInstrs env f parLoopTagsAll
      { locals := locs3, globals := setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b - 4),
        mem := mem2, stack := [] } = .ok ctrl st') :
    (ctrl = .br 1 ∧ AllDeclsLt E maxDecl root ∧ CacheValid E st'.mem ∧
      st'.locals 2 = spBase ∧ st'.stack = []) ∨
    (ctrl = .br 0 ∧ ∃ S', ParLoopInv E root maxDecl spBase S' st') ∨
    ctrl = .br 2 := by
  have hspBaseLe := hinv.spBase_le; have hspLim := hinv.sp_le_lim
  have hspAl := hinv.sp_align; have hspBaseGe := hinv.spBase_ge; have hspBaseAl := hinv.spBase_al
  dsimp only at hspBaseLe hspLim hspAl
  let sp := gls Deep.GlobalId.g_sp_b
  have hspEqG : sp = gls Deep.GlobalId.g_sp_b := rfl
  rw [← hspEqG] at hspBaseLe hspLim hspAl hltSp hsp4 hpop2 hstkSeg0 h10
  let gls1 := setAt gls Deep.GlobalId.g_sp_b (sp - 4)
  let tag := E.tag e
  have heff4 : effectiveAddr (locs3 4) 0x06800004 = some ((0x06800004 : UInt32) + locs3 4) := by
    rw [hl4]; exact eff_exprSeg0 heSeg0 (by decide) (by decide)
  have heff8 : effectiveAddr (locs3 4) 0x06800008 = some ((0x06800008 : UInt32) + locs3 4) := by
    rw [hl4]; exact eff_exprSeg0 heSeg0 (by decide) (by decide)
  have heffC : effectiveAddr (locs3 4) 0x0680000C = some ((0x0680000C : UInt32) + locs3 4) := by
    rw [hl4]; exact eff_exprSeg0 heSeg0 (by decide) (by decide)
  have heff10 : effectiveAddr (locs3 4) 0x06800010 = some ((0x06800010 : UInt32) + locs3 4) := by
    rw [hl4]; exact eff_exprSeg0 heSeg0 (by decide) (by decide)
  change byteEvalInstrs env f
    ((((((((parLoopTagApp ++ parLoopTagConst) ++ parLoopTagLamForall) ++ parLoopTagLet) ++
      parLoopTagLitNat) ++ parLoopTagLitStr) ++ parLoopTagProj) ++ parLoopTagMData) ++ [.br 0])
    { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok ctrl st' at h10
  -- 1. Tag 4: App (a = fn, b = arg)
  have hpreT4 : byteEvalInstrs env 10 [.localGet 6, .i32Const 4, .i32Eq]
      { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
      .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 4)] } := by
    simp [byteEvalInstrs, byteEvalInstr, hl6, tag]
  obtain ⟨f11, _, h11⟩ := byteEvalInstrs_det_prefix hpreT4 h10
  rcases byteEvalInstrs_ifEmpty_elim h11 with ⟨ht4, f12, _, hthen4⟩ | ⟨hnt4, f12, _, helse4⟩
  · have htag4 : E.tag e = 4 := beq_iff_eq.mp (by cases hb : (tag == 4) <;> simp [hb, boolToU32] at ht4; rfl)
    have hbody4 : ∀ {cb stb},
        byteEvalInstrs env f12 [
          .localGet 4, .i32Load 2 0x06800008, .call Deep.FuncId.chk_spb_push, .i32Eqz,
          .ifElse .empty [.br 4] [],
          .localGet 4, .i32Load 2 0x06800004, .call Deep.FuncId.chk_spb_push, .i32Eqz,
          .ifElse .empty [.br 4] [], .br 1
        ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
        cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
      intro cb stb hb
      rcases parPushChildLoad_elim H (childVal := E.b e) heff8 (by dsimp only; rw [hl4]; exact (hexpr2 e heSeg0).2.2.1) rfl hb with
        rfl | ⟨fa1, memA, _, hltA, hstA, ha1⟩
      · exact Or.inl rfl
      · have hglA : gls1 Deep.GlobalId.g_sp_b = sp - 4 := by simp [gls1, setAt]
        dsimp only at hltA hstA; rw [hglA] at hltA hstA
        have hexprA := memMatchesExprGraph_of_store_spb (by omega) hltA hstA hexpr2
        rcases parPushChildLoad_elim H (childVal := E.a e) heff4 (by dsimp only; rw [hl4]; exact (hexprA e heSeg0).2.1) rfl ha1 with
          rfl | ⟨fa2, memB, _, hltB, hstB, hbr1⟩
        · exact Or.inl rfl
        · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_br_elim hbr1
          right; refine ⟨rfl, ?_⟩
          have hle1 : spBase.toNat ≤ (sp - 4).toNat := by omega
          have hsp1_4 : ((sp - 4) + 4).toNat = (sp - 4).toNat + 4 := by
            rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
            rw [h4, Nat.mod_eq_of_lt (by omega)]
          simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte] at hltB hstB
          have hsp2_4 : (((sp - 4) + 4) + 4).toNat = ((sp - 4) + 4).toNat + 4 := by
            rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
            rw [h4, Nat.mod_eq_of_lt (by omega)]
          have hcacheA : CacheInv E maxDecl (fun z => S z ∨ z = e) memA :=
            cacheInv_of_store_spb (by omega) hltA hstA hcache2
          have hcacheB : CacheInv E maxDecl (fun z => S z ∨ z = e) memB :=
            cacheInv_of_store_spb (by omega) hltB hstB hcacheA
          have hexprB := memMatchesExprGraph_of_store_spb (by omega) hltB hstB hexprA
          have hstkA := onStack_push_seg0 hle1 hltA (by omega) hstA hstkSeg0
            (hinv.seg0_closed e (E.b e) heSeg0 ⟨he0, Or.inl ⟨htag4, Or.inr rfl⟩⟩)
          have hstkB := onStack_push_seg0 (by omega) hltB (by omega) hstB hstkA
            (hinv.seg0_closed e (E.a e) heSeg0 ⟨he0, Or.inl ⟨htag4, Or.inl rfl⟩⟩)
          exact mk_next_inv hinv
            (fun y hy => by
              rcases hpop2 y hy with hy1 | rfl
              · left; simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                exact onStack_push_old (by omega) hltB (by omega) hstB (onStack_push_old hle1 hltA (by omega) hstA hy1)
              · exact Or.inr rfl)
            (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
            (by simp [gls1, setAt]; omega)
            hl1 hl2 hl9 hl10 rfl hexprB
            (by simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]; exact hstkB)
            hcacheB
            ⟨(fun ht => by rw [htag4] at ht; cases ht), (fun ht => by rw [htag4] at ht; cases ht),
             (fun ht => by rw [htag4] at ht; cases ht), (fun ht => by rw [htag4] at ht; cases ht)⟩
            (fun y hxy => by
              simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
              rcases hxy with ⟨_, ⟨_, rfl | rfl⟩ | ⟨h56, _⟩ | ⟨h7, _⟩ | ⟨h10, _⟩ | ⟨h11, _⟩⟩
              · exact onStack_push_new (by omega) hltB (by omega) hstB
              · exact onStack_push_old (by omega) hltB (by omega) hstB (onStack_push_new hle1 hltA (by omega) hstA)
              · rcases h56 with h | h <;> rw [htag4] at h <;> cases h
              · rw [htag4] at h7; cases h7
              · rw [htag4] at h10; cases h10
              · rw [htag4] at h11; cases h11)
    rcases hthen4 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
    · rcases hbody4 hb with hc | ⟨hc, _⟩ <;> cases hc
    · rcases hbody4 hb with hc | ⟨hc, _⟩ <;> cases hc
    · rcases hbody4 hb with hc | ⟨hc, _⟩ <;> cases hc
    · rcases hbody4 hb with hc | ⟨hc, hinv'⟩
      · cases hc; exact Or.inr (Or.inr rfl)
      · cases hc; exact Or.inr (Or.inl ⟨rfl, _, hinv'⟩)
  · -- 2. Not tag 4 -> Tag 3: Const (a = name)
    have hnt4' : E.tag e ≠ 4 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 4) <;> simp [hb, boolToU32] at hnt4; rfl)
    have hpreT3 : byteEvalInstrs env 10 [.localGet 6, .i32Const 3, .i32Eq]
        { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
        .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 3)] } := by
      simp [byteEvalInstrs, byteEvalInstr, hl6, tag]
    obtain ⟨f13, _, h13⟩ := byteEvalInstrs_det_prefix hpreT3 helse4
    rcases byteEvalInstrs_ifEmpty_elim h13 with ⟨ht3, f14, _, hthen3⟩ | ⟨hnt3, f14, _, helse3⟩
    · have htag3 : E.tag e = 3 := beq_iff_eq.mp (by cases hb : (tag == 3) <;> simp [hb, boolToU32] at ht3; rfl)
      have hbody3 : ∀ {cb stb},
          byteEvalInstrs env f14 [
            .localGet 4, .i32Load 2 0x06800004, .localSet 7,
            .localGet 7, .call Deep.FuncId.env_find, .localSet 8,
            .localGet 8, .i32Eqz, .localGet 8, .localGet 1, .i32GeU, .i32Or,
            .ifElse .empty [.i32Const 2, .localGet 7, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
            .br 1
          ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
          cb = .br 3 ∨ (cb = .br 1 ∧ 0 < (E.envFind (E.a e)).toNat ∧ (E.envFind (E.a e)).toNat < maxDecl.toNat ∧
            stb.globals = gls1 ∧ stb.mem = mem2 ∧ stb.stack = [] ∧
            stb.locals 1 = maxDecl ∧ stb.locals 2 = spBase ∧
            (stb.locals 9 ≠ 0xFFFFFFFF → stb.locals 9 = E.envFind E.natName) ∧
            (stb.locals 10 ≠ 0xFFFFFFFF → stb.locals 10 = E.envFind E.strName)) := by
        intro cb stb hb
        have hs0 : ∀ f, byteEvalInstr env (f + 1) (.localGet 4) { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
            .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [locs3 4] } := fun _ => rfl
        obtain ⟨fa1, _, ha1⟩ := byteEvalInstrs_step hs0 hb
        cases hldA : mem2.load32 ((0x06800004 : UInt32) + locs3 4) with
        | none =>
          exact False.elim (byteEvalInstrs_load32_none_absurd heff4 hldA ha1)
        | some nm =>
          have hnm : nm = E.a e := by
            unfold ByteMem.load32 at hldA; split at hldA <;> cases hldA
            rw [hl4]; exact (hexpr2 e heSeg0).2.1
          subst hnm
          have hsLd : ∀ f, byteEvalInstr env (f + 1) (.i32Load 2 0x06800004)
              { locals := locs3, globals := gls1, mem := mem2, stack := [locs3 4] } =
              .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [E.a e] } := by
            intro _; simp [byteEvalInstr, heff4, hldA]
          obtain ⟨fa2, _, ha2⟩ := byteEvalInstrs_step hsLd ha1
          let locs4 := setAt locs3 7 (E.a e)
          have hpreF : byteEvalInstrs env 10 [.localSet 7, .localGet 7]
              { locals := locs3, globals := gls1, mem := mem2, stack := [E.a e] } =
              .ok .normal { locals := locs4, globals := gls1, mem := mem2, stack := [E.a e] } := by
            simp [byteEvalInstrs, byteEvalInstr, locs4, setAt]
          obtain ⟨fa3, _, ha3⟩ := byteEvalInstrs_det_prefix hpreF ha2
          obtain ⟨fa4, stD, _, hcD, ha4⟩ := byteEvalInstrs_call_cons_elim ha3
          obtain ⟨_, rfl⟩ := H.h_env_find fa4 locs4 gls1 mem2 (E.a e) [] .normal stD hcD
          let locs5 := setAt locs4 8 (E.envFind (E.a e))
          have hs8 : ∀ f, byteEvalInstr env (f + 1) (.localSet 8)
              { locals := locs4, globals := gls1, mem := mem2, stack := [E.envFind (E.a e)] } =
              .ok .normal { locals := locs5, globals := gls1, mem := mem2, stack := [] } := fun _ => rfl
          obtain ⟨fa5, _, ha5⟩ := byteEvalInstrs_step hs8 ha4
          rcases parCheckDeclLt_elim (dIdx := 8) (errIdx := 7) rfl ha5 with rfl | ⟨hpos, hlt, fa6, _, hbr1⟩
          · exact Or.inl rfl
          · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_br_elim hbr1
            have hl8 : locs5 8 = E.envFind (E.a e) := by simp [locs5, setAt]
            have hl1' : locs5 1 = maxDecl := by simp [locs5, locs4, setAt, hl1]
            dsimp only at hpos hlt; rw [hl8] at hpos hlt; rw [hl1'] at hlt
            exact Or.inr ⟨rfl, hpos, hlt, rfl, rfl, rfl, hl1',
              by simp [locs5, locs4, setAt, hl2],
              by simp [locs5, locs4, setAt]; exact hl9,
              by simp [locs5, locs4, setAt]; exact hl10⟩
      rcases hthen3 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
      · rcases hbody3 hb with hc | ⟨hc, _⟩ <;> cases hc
      · rcases hbody3 hb with hc | ⟨hc, _⟩ <;> cases hc
      · rcases hbody3 hb with hc | ⟨hc, _⟩ <;> cases hc
      · rcases hbody3 hb with hc | ⟨hc, hpos, hlt, hgl, hmem, hstk, hl1', hl2', hl9', hl10'⟩
        · cases hc; exact Or.inr (Or.inr rfl)
        · cases hc; right; left; refine ⟨rfl, fun z => S z ∨ z = e, ?_⟩
          exact mk_next_inv hinv
            (by rw [hgl, hmem]; simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]; exact hpop2)
            (by rw [hgl]; simp [gls1, setAt]; omega) (by rw [hgl]; simp [gls1, setAt]; omega)
            (by rw [hgl]; simp [gls1, setAt]; omega)
            hl1' hl2' hl9' hl10' hstk
            (by rw [hmem]; exact hexpr2)
            (by rw [hgl, hmem]; simpa [gls1, setAt] using hstkSeg0)
            (by rw [hmem]; exact hcache2)
            ⟨fun _ => ⟨hpos, hlt⟩, (fun ht => by rw [htag3] at ht; cases ht), (fun ht => by rw [htag3] at ht; cases ht), (fun ht => by rw [htag3] at ht; cases ht)⟩
            (fun y hxy => by unfold ExprChild at hxy; simp [htag3] at hxy)
    · -- 3. Not tag 3 -> Tags 5/6: Lam/ForallE (b = dom, c = body)
      have hnt3' : E.tag e ≠ 3 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 3) <;> simp [hb, boolToU32] at hnt3; rfl)
      have hpreT56 : byteEvalInstrs env 12 [.localGet 6, .i32Const 5, .i32Eq, .localGet 6, .i32Const 6, .i32Eq, .i32Or]
          { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
          .ok .normal { locals := locs3, globals := gls1, mem := mem2,
                        stack := [boolToU32 (tag == 5) ||| boolToU32 (tag == 6)] } := by
        simp [byteEvalInstrs, byteEvalInstr, hl6, tag]
      obtain ⟨f15, _, h15⟩ := byteEvalInstrs_det_prefix hpreT56 helse3
      rcases byteEvalInstrs_ifEmpty_elim h15 with ⟨ht56, f16, _, hthen56⟩ | ⟨hnt56, f16, _, helse56⟩
      · have htag56 : E.tag e = 5 ∨ E.tag e = 6 := by
          cases h5 : (tag == 5) <;> cases h6 : (tag == 6) <;> simp [h5, h6, boolToU32] at ht56
          · exact Or.inr (beq_iff_eq.mp h6)
          · exact Or.inl (beq_iff_eq.mp h5)
          · exact Or.inl (beq_iff_eq.mp h5)
        have hbody56 : ∀ {cb stb},
            byteEvalInstrs env f16 [
              .localGet 4, .i32Load 2 0x0680000C, .call Deep.FuncId.chk_spb_push, .i32Eqz,
              .ifElse .empty [.br 4] [],
              .localGet 4, .i32Load 2 0x06800008, .call Deep.FuncId.chk_spb_push, .i32Eqz,
              .ifElse .empty [.br 4] [], .br 1
            ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
            cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
          intro cb stb hb
          rcases parPushChildLoad_elim H (childVal := E.c e) heffC (by dsimp only; rw [hl4]; exact (hexpr2 e heSeg0).2.2.2.1) rfl hb with
            rfl | ⟨fa1, memA, _, hltA, hstA, ha1⟩
          · exact Or.inl rfl
          · have hglA : gls1 Deep.GlobalId.g_sp_b = sp - 4 := by simp [gls1, setAt]
            dsimp only at hltA hstA; rw [hglA] at hltA hstA
            have hexprA := memMatchesExprGraph_of_store_spb (by omega) hltA hstA hexpr2
            rcases parPushChildLoad_elim H (childVal := E.b e) heff8 (by dsimp only; rw [hl4]; exact (hexprA e heSeg0).2.2.1) rfl ha1 with
              rfl | ⟨fa2, memB, _, hltB, hstB, hbr1⟩
            · exact Or.inl rfl
            · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_br_elim hbr1
              right; refine ⟨rfl, ?_⟩
              have hle1 : spBase.toNat ≤ (sp - 4).toNat := by omega
              have hsp1_4 : ((sp - 4) + 4).toNat = (sp - 4).toNat + 4 := by
                rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                rw [h4, Nat.mod_eq_of_lt (by omega)]
              simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte] at hltB hstB
              have hsp2_4 : (((sp - 4) + 4) + 4).toNat = ((sp - 4) + 4).toNat + 4 := by
                rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                rw [h4, Nat.mod_eq_of_lt (by omega)]
              have hcacheA := cacheInv_of_store_spb (by omega) hltA hstA hcache2
              have hcacheB := cacheInv_of_store_spb (by omega) hltB hstB hcacheA
              have hexprB := memMatchesExprGraph_of_store_spb (by omega) hltB hstB hexprA
              have hstkA := onStack_push_seg0 hle1 hltA (by omega) hstA hstkSeg0
                (hinv.seg0_closed e (E.c e) heSeg0 ⟨he0, Or.inr (Or.inl ⟨htag56, Or.inr rfl⟩)⟩)
              have hstkB := onStack_push_seg0 (by omega) hltB (by omega) hstB hstkA
                (hinv.seg0_closed e (E.b e) heSeg0 ⟨he0, Or.inr (Or.inl ⟨htag56, Or.inl rfl⟩)⟩)
              exact mk_next_inv hinv
                (fun y hy => by
                  rcases hpop2 y hy with hy1 | rfl
                  · left; simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                    exact onStack_push_old (by omega) hltB (by omega) hstB (onStack_push_old hle1 hltA (by omega) hstA hy1)
                  · exact Or.inr rfl)
                (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
                (by simp [gls1, setAt]; omega)
                hl1 hl2 hl9 hl10 rfl hexprB
                (by simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]; exact hstkB)
                hcacheB
                ⟨(fun ht => by rcases htag56 with h | h <;> rw [h] at ht <;> cases ht),
                 (fun ht => by rcases htag56 with h | h <;> rw [h] at ht <;> cases ht),
                 (fun ht => by rcases htag56 with h | h <;> rw [h] at ht <;> cases ht),
                 (fun ht => by rcases htag56 with h | h <;> rw [h] at ht <;> cases ht)⟩
                (fun y hxy => by
                  simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                  rcases hxy with ⟨_, ⟨h4, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h7, _⟩ | ⟨h10, _⟩ | ⟨h11, _⟩⟩
                  · rcases htag56 with h | h <;> rw [h] at h4 <;> cases h4
                  · exact onStack_push_new (by omega) hltB (by omega) hstB
                  · exact onStack_push_old (by omega) hltB (by omega) hstB (onStack_push_new hle1 hltA (by omega) hstA)
                  · rcases htag56 with h | h <;> rw [h] at h7 <;> cases h7
                  · rcases htag56 with h | h <;> rw [h] at h10 <;> cases h10
                  · rcases htag56 with h | h <;> rw [h] at h11 <;> cases h11)
        rcases hthen56 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
        · rcases hbody56 hb with hc | ⟨hc, _⟩ <;> cases hc
        · rcases hbody56 hb with hc | ⟨hc, _⟩ <;> cases hc
        · rcases hbody56 hb with hc | ⟨hc, _⟩ <;> cases hc
        · rcases hbody56 hb with hc | ⟨hc, hinv'⟩
          · cases hc; exact Or.inr (Or.inr rfl)
          · cases hc; exact Or.inr (Or.inl ⟨rfl, _, hinv'⟩)
      · -- 4. Not 5/6 -> Tag 7: LetE (b = ty, c = val, d = body)
        have hnt56' : E.tag e ≠ 5 ∧ E.tag e ≠ 6 := by
          cases h5 : (tag == 5) <;> cases h6 : (tag == 6) <;> simp [h5, h6, boolToU32] at hnt56
          exact ⟨beq_eq_false_iff_ne.mp h5, beq_eq_false_iff_ne.mp h6⟩
        have hpreT7 : byteEvalInstrs env 10 [.localGet 6, .i32Const 7, .i32Eq]
            { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
            .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 7)] } := by
          simp [byteEvalInstrs, byteEvalInstr, hl6, tag]
        obtain ⟨f17, _, h17⟩ := byteEvalInstrs_det_prefix hpreT7 helse56
        rcases byteEvalInstrs_ifEmpty_elim h17 with ⟨ht7, f18, _, hthen7⟩ | ⟨hnt7, f18, _, helse7⟩
        · have htag7 : E.tag e = 7 := beq_iff_eq.mp (by cases hb : (tag == 7) <;> simp [hb, boolToU32] at ht7; rfl)
          have hbody7 : ∀ {cb stb},
              byteEvalInstrs env f18 [
                .localGet 4, .i32Load 2 0x06800010, .call Deep.FuncId.chk_spb_push, .i32Eqz,
                .ifElse .empty [.br 4] [],
                .localGet 4, .i32Load 2 0x0680000C, .call Deep.FuncId.chk_spb_push, .i32Eqz,
                .ifElse .empty [.br 4] [],
                .localGet 4, .i32Load 2 0x06800008, .call Deep.FuncId.chk_spb_push, .i32Eqz,
                .ifElse .empty [.br 4] [], .br 1
              ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
              cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
            intro cb stb hb
            rcases parPushChildLoad_elim H (childVal := E.d e) heff10 (by dsimp only; rw [hl4]; exact (hexpr2 e heSeg0).2.2.2.2) rfl hb with
              rfl | ⟨fa1, memA, _, hltA, hstA, ha1⟩
            · exact Or.inl rfl
            · have hglA : gls1 Deep.GlobalId.g_sp_b = sp - 4 := by simp [gls1, setAt]
              dsimp only at hltA hstA; rw [hglA] at hltA hstA
              have hexprA := memMatchesExprGraph_of_store_spb (by omega) hltA hstA hexpr2
              rcases parPushChildLoad_elim H (childVal := E.c e) heffC (by dsimp only; rw [hl4]; exact (hexprA e heSeg0).2.2.2.1) rfl ha1 with
                rfl | ⟨fa2, memB, _, hltB, hstB, ha2⟩
              · exact Or.inl rfl
              · have hsp1_4 : ((sp - 4) + 4).toNat = (sp - 4).toNat + 4 := by
                  rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                  rw [h4, Nat.mod_eq_of_lt (by omega)]
                simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte] at hltB hstB
                have hexprB := memMatchesExprGraph_of_store_spb (by omega) hltB hstB hexprA
                rcases parPushChildLoad_elim H (childVal := E.b e) heff8 (by dsimp only; rw [hl4]; exact (hexprB e heSeg0).2.2.1) rfl ha2 with
                  rfl | ⟨fa3, memC, _, hltC, hstC, hbr1⟩
                · exact Or.inl rfl
                · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_br_elim hbr1
                  right; refine ⟨rfl, ?_⟩
                  have hle1 : spBase.toNat ≤ (sp - 4).toNat := by omega
                  have hsp2_4 : (((sp - 4) + 4) + 4).toNat = ((sp - 4) + 4).toNat + 4 := by
                    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                    rw [h4, Nat.mod_eq_of_lt (by omega)]
                  simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte] at hltC hstC
                  have hsp3_4 : ((((sp - 4) + 4) + 4) + 4).toNat = (((sp - 4) + 4) + 4).toNat + 4 := by
                    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                    rw [h4, Nat.mod_eq_of_lt (by omega)]
                  have hcacheA := cacheInv_of_store_spb (by omega) hltA hstA hcache2
                  have hcacheB := cacheInv_of_store_spb (by omega) hltB hstB hcacheA
                  have hcacheC := cacheInv_of_store_spb (by omega) hltC hstC hcacheB
                  have hexprC := memMatchesExprGraph_of_store_spb (by omega) hltC hstC hexprB
                  have hstkA := onStack_push_seg0 hle1 hltA (by omega) hstA hstkSeg0
                    (hinv.seg0_closed e (E.d e) heSeg0 ⟨he0, Or.inr (Or.inr (Or.inl ⟨htag7, Or.inr (Or.inr rfl)⟩))⟩)
                  have hstkB := onStack_push_seg0 (by omega) hltB (by omega) hstB hstkA
                    (hinv.seg0_closed e (E.c e) heSeg0 ⟨he0, Or.inr (Or.inr (Or.inl ⟨htag7, Or.inr (Or.inl rfl)⟩))⟩)
                  have hstkC := onStack_push_seg0 (by omega) hltC (by omega) hstC hstkB
                    (hinv.seg0_closed e (E.b e) heSeg0 ⟨he0, Or.inr (Or.inr (Or.inl ⟨htag7, Or.inl rfl⟩))⟩)
                  exact mk_next_inv hinv
                    (fun y hy => by
                      rcases hpop2 y hy with hy1 | rfl
                      · left; simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                        exact onStack_push_old (by omega) hltC (by omega) hstC
                          (onStack_push_old (by omega) hltB (by omega) hstB (onStack_push_old hle1 hltA (by omega) hstA hy1))
                      · exact Or.inr rfl)
                    (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
                    (by simp [gls1, setAt]; omega)
                    hl1 hl2 hl9 hl10 rfl hexprC
                    (by simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]; exact hstkC)
                    hcacheC
                    ⟨(fun ht => by rw [htag7] at ht; cases ht), (fun ht => by rw [htag7] at ht; cases ht),
                     (fun ht => by rw [htag7] at ht; cases ht), (fun ht => by rw [htag7] at ht; cases ht)⟩
                    (fun y hxy => by
                      simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                      rcases hxy with ⟨_, ⟨h4, _⟩ | ⟨h56, _⟩ | ⟨_, rfl | rfl | rfl⟩ | ⟨h10, _⟩ | ⟨h11, _⟩⟩
                      · rw [htag7] at h4; cases h4
                      · rcases h56 with h | h <;> rw [htag7] at h <;> cases h
                      · exact onStack_push_new (by omega) hltC (by omega) hstC
                      · exact onStack_push_old (by omega) hltC (by omega) hstC (onStack_push_new (by omega) hltB (by omega) hstB)
                      · exact onStack_push_old (by omega) hltC (by omega) hstC
                          (onStack_push_old (by omega) hltB (by omega) hstB (onStack_push_new hle1 hltA (by omega) hstA))
                      · rw [htag7] at h10; cases h10
                      · rw [htag7] at h11; cases h11)
          rcases hthen7 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
          · rcases hbody7 hb with hc | ⟨hc, _⟩ <;> cases hc
          · rcases hbody7 hb with hc | ⟨hc, _⟩ <;> cases hc
          · rcases hbody7 hb with hc | ⟨hc, _⟩ <;> cases hc
          · rcases hbody7 hb with hc | ⟨hc, hinv'⟩
            · cases hc; exact Or.inr (Or.inr rfl)
            · cases hc; exact Or.inr (Or.inl ⟨rfl, _, hinv'⟩)
        · -- 5. Delegate tags 8–11 to `par_loop_tags_8_11`!
          have hnt7' : E.tag e ≠ 7 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 7) <;> simp [hb, boolToU32] at hnt7; rfl)
          exact par_loop_tags_8_11 H hinv hltSp hsp4 hl1 hl2 hl3 hl6
            he0 heSeg0 hexpr2 hstkSeg0 hl9 hl10 hcache2 hpop2 hnt3' hnt4' hnt56' hnt7' helse7

/-- Standalone evaluation of the first cache store `store32 caddr e` + loading `caddr, maxDecl`. -/
private theorem eval_cache_st1_prefix (env : ModuleEnv) (locs gls : Nat → UInt32) (mem mem1 : ByteMem)
    (e maxDecl caddr : UInt32)
    (hl1 : locs 1 = maxDecl) (hl3 : locs 3 = e) (hl5 : locs 5 = caddr)
    (hst1 : mem.store32 caddr e = some mem1) :
    byteEvalInstrs env 10 [.localGet 5, .localGet 3, .i32Store 2 0, .localGet 5, .localGet 1]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem1, stack := [maxDecl, caddr] } := by
  simp only [byteEvalInstrs, byteEvalInstr, hl1, hl3, hl5, eff_add_zero, hst1]

/-- Standalone evaluation of the 6-instruction cache-write prefix in the cache-miss path. -/
private theorem eval_cache_store_prefix (env : ModuleEnv) (locs gls : Nat → UInt32) (mem mem1 mem2 : ByteMem)
    (e maxDecl caddr : UInt32)
    (hl1 : locs 1 = maxDecl) (hl3 : locs 3 = e) (hl5 : locs 5 = caddr)
    (heff4 : effectiveAddr caddr 4 = some (caddr + 4))
    (hst1 : mem.store32 caddr e = some mem1)
    (hst2 : mem1.store32 (caddr + 4) maxDecl = some mem2) :
    byteEvalInstrs env 12
      [.localGet 5, .localGet 3, .i32Store 2 0,
       .localGet 5, .localGet 1, .i32Store 2 4]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem2, stack := [] } := by
  simp only [byteEvalInstrs, byteEvalInstr, hl1, hl3, hl5, eff_add_zero, heff4, hst1, hst2]

/-- Helper for the cache-miss branch of `par_loop_body_step` (store `(e, maxDecl)` + dispatch). -/
private theorem par_loop_cache_miss {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {root maxDecl spBase e : UInt32} {S : UInt32 → Prop}
    {locs gls locs2 : Nat → UInt32} {mem : ByteMem} {f7 : Nat} {ctrl : Control} {st' : ByteState}
    (hinv : ParLoopInv E root maxDecl spBase S { locals := locs, globals := gls, mem := mem, stack := [] })
    (hltSp : spBase.toNat < (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp4 : (gls Deep.GlobalId.g_sp_b - 4).toNat = (gls Deep.GlobalId.g_sp_b).toNat - 4)
    (heEq : e = mem.read32 (gls Deep.GlobalId.g_sp_b - 4))
    (he0 : e ≠ 0) (heSeg0 : e.toNat < 0x015FFFF0)
    (hl1 : locs2 1 = maxDecl) (hl2 : locs2 2 = spBase)
    (hl3 : locs2 3 = e) (hl4 : locs2 4 = e <<< (5 &&& 31))
    (hl5 : locs2 5 = parCacheAddr e) (hl6 : locs2 6 = E.tag e)
    (hl9 : locs2 9 ≠ 0xFFFFFFFF → locs2 9 = E.envFind E.natName)
    (hl10 : locs2 10 ≠ 0xFFFFFFFF → locs2 10 = E.envFind E.strName)
    (hmiss : byteEvalInstrs env (f7 + 1)
      ([.localGet 5, .localGet 3, .i32Store 2 0,
        .localGet 5, .localGet 1, .i32Store 2 4] ++ parLoopTagsAll)
      { locals := locs2, globals := setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b - 4),
        mem := mem, stack := [] } = .ok ctrl st') :
    (ctrl = .br 1 ∧ AllDeclsLt E maxDecl root ∧ CacheValid E st'.mem ∧
      st'.locals 2 = spBase ∧ st'.stack = []) ∨
    (ctrl = .br 0 ∧ ∃ S', ParLoopInv E root maxDecl spBase S' st') ∨
    ctrl = .br 2 := by
  have hspBaseGe := hinv.spBase_ge
  have hspLim := hinv.sp_le_lim; dsimp only at hspLim
  have hspAl := hinv.sp_align; dsimp only at hspAl
  let gls1 := setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b - 4)
  have hcb : (parCacheAddr e).toNat + 8 ≤ 0x38800000 := (parCacheAddr_bounds e).2.1
  have heff4 : effectiveAddr (parCacheAddr e) 4 = some (parCacheAddr e + 4) := by
    rw [← u32_add4_comm]; exact eff_add_four (by omega)
  cases hst1 : mem.store32 (parCacheAddr e) e with
  | none =>
    have hpreA : byteEvalInstrs env 5 [.localGet 5, .localGet 3]
        { locals := locs2, globals := gls1, mem := mem, stack := [] } =
        .ok .normal { locals := locs2, globals := gls1, mem := mem, stack := [e, parCacheAddr e] } := by
      rw [← hl5, ← hl3]; rfl
    obtain ⟨fA, _, hA⟩ := byteEvalInstrs_det_prefix hpreA hmiss
    exact False.elim (byteEvalInstrs_store32_none_absurd (eff_add_zero (parCacheAddr e)) hst1 hA)
  | some mem1 =>
    cases hst2 : mem1.store32 (parCacheAddr e + 4) maxDecl with
    | none =>
      have hpreSt1 := eval_cache_st1_prefix env locs2 gls1 mem mem1 e maxDecl (parCacheAddr e) hl1 hl3 hl5 hst1
      obtain ⟨f7', _, h7'⟩ := byteEvalInstrs_det_prefix hpreSt1 hmiss
      exact False.elim (byteEvalInstrs_store32_none_absurd heff4 hst2 h7')
    | some mem2 =>
      have hpreStore := eval_cache_store_prefix env locs2 gls1 mem mem1 mem2 e maxDecl (parCacheAddr e)
        hl1 hl3 hl5 heff4 hst1 hst2
      obtain ⟨f8, _, h8⟩ := byteEvalInstrs_det_prefix hpreStore hmiss
      have hcache2 : CacheInv E maxDecl (fun z => S z ∨ z = e) mem2 :=
        cacheInv_write_pair hinv.cache_inv hst1 hst2
      have hexpr2 : MemMatchesExprGraph E mem2 :=
        memMatchesExprGraph_of_store_cache hst1 hst2 hinv.expr_mem
      have hpop2 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b) mem y →
          OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y ∨ y = e := by
        intro y hy
        rcases onStack_pop hspBaseGe hltSp hspAl hy with hy1 | hye
        · exact Or.inl (onStack_of_store_cache hspBaseGe (by omega) hst1 hst2 hy1)
        · exact Or.inr (hye.trans heEq.symm)
      have hstkSeg0 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y → y.toNat < 0x015FFFF0 := by
        intro y ⟨a, hlo, hhi, hal, hrd⟩
        have ⟨heLo, heHi, _⟩ := parCacheAddr_bounds e
        have he4 := parCacheAddr_add4_toNat e
        have hrd0 : mem.read32 a = y := by
          rw [← ByteMem.read32_store32_disjoint hst1 (by omega) (by omega) (by omega),
              ← ByteMem.read32_store32_disjoint hst2 (by omega) (by omega) (by omega)]
          exact hrd
        have hstk0 := hinv.stk_seg0; dsimp only at hstk0
        exact hstk0 y ⟨a, hlo, by omega, hal, hrd0⟩
      exact par_loop_tags_3_7 (locs3 := locs2) H hinv hltSp hsp4
        hl1 hl2 hl3 hl4 hl6 hl9 hl10 he0 heSeg0 hexpr2 hstkSeg0 hcache2 hpop2 h8

/-- Standalone evaluation of the loop-header stack-empty check (`g_sp_b ≤ spBase`). -/
private theorem eval_loop_hdr_check (env : ModuleEnv) (locs gls : Nat → UInt32) (mem : ByteMem)
    (spBase : UInt32) (hl2 : locs 2 = spBase) :
    byteEvalInstrs env 10 [.globalGet Deep.GlobalId.g_sp_b, .localGet 2, .i32LeU]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem,
                    stack := [boolToU32 (gls Deep.GlobalId.g_sp_b ≤ spBase)] } := by
  rw [← hl2]; rfl

/-- Standalone evaluation of popping `g_sp_b := sp - 4` when `¬(sp ≤ spBase)`. -/
private theorem eval_loop_pop_sp (env : ModuleEnv) (locs gls : Nat → UInt32) (mem : ByteMem)
    (spBase : UInt32) (hdone : ¬(gls Deep.GlobalId.g_sp_b ≤ spBase)) :
    byteEvalInstrs env 12
      [.brIf 1, .globalGet Deep.GlobalId.g_sp_b, .i32Const 4, .i32Sub, .globalSet Deep.GlobalId.g_sp_b,
       .globalGet Deep.GlobalId.g_sp_b]
      { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (gls Deep.GlobalId.g_sp_b ≤ spBase)] } =
      .ok .normal { locals := locs, globals := setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b - 4),
                    mem := mem, stack := [gls Deep.GlobalId.g_sp_b - 4] } := by
  simp only [byteEvalInstrs, byteEvalInstr, hdone, decide_false, boolToU32_ne_zero, Bool.false_eq_true,
    ↓reduceIte, setAt, beq_self_eq_true]

/-- Standalone evaluation of loading `e` into local 3 from `sp - 4` and testing `e == 0`. -/
private theorem eval_loop_load_e (env : ModuleEnv) (locs gls1 : Nat → UInt32) (mem : ByteMem)
    (addr e : UInt32) (hld : mem.load32 addr = some e) :
    byteEvalInstrs env 10 [.i32Load 2 0, .localSet 3, .localGet 3, .i32Eqz]
      { locals := locs, globals := gls1, mem := mem, stack := [addr] } =
      .ok .normal { locals := setAt locs 3 e, globals := gls1, mem := mem, stack := [boolToU32 (e == 0)] } := by
  simp only [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld, setAt, beq_self_eq_true, ↓reduceIte]

/-- Standalone evaluation of computing `eoff = e <<< 5` into local 4 when `e ≠ 0`. -/
private theorem eval_loop_eoff (env : ModuleEnv) (locs1 gls1 : Nat → UInt32) (mem : ByteMem) (e : UInt32)
    (hl3 : locs1 3 = e) (he0 : e ≠ 0) :
    byteEvalInstrs env 12
      [.brIf 0, .localGet 3, .i32Const 5, .i32Shl, .localSet 4, .localGet 4]
      { locals := locs1, globals := gls1, mem := mem, stack := [boolToU32 (e == 0)] } =
      .ok .normal { locals := setAt locs1 4 (e <<< (5 &&& 31)), globals := gls1, mem := mem,
                    stack := [e <<< (5 &&& 31)] } := by
  have he0F : (e == 0) = false := beq_eq_false_iff_ne.mpr he0
  simp only [byteEvalInstrs, byteEvalInstr, he0F, boolToU32_ne_zero, Bool.false_eq_true, ↓reduceIte,
    hl3, setAt, beq_self_eq_true]

/-- Standalone evaluation of loading `tag` into local 6 and testing `tag ≤ 2`. -/
private theorem eval_loop_load_tag (env : ModuleEnv) (locsEoff gls1 : Nat → UInt32) (mem : ByteMem)
    (eoff tag : UInt32)
    (heff0 : effectiveAddr eoff 0x06800000 = some ((0x06800000 : UInt32) + eoff))
    (hldTag : mem.load32 ((0x06800000 : UInt32) + eoff) = some tag) :
    byteEvalInstrs env 12
      [.i32Load 2 0x06800000, .localSet 6, .localGet 6, .i32Const 2, .i32LeU]
      { locals := locsEoff, globals := gls1, mem := mem, stack := [eoff] } =
      .ok .normal { locals := setAt locsEoff 6 tag, globals := gls1, mem := mem,
                    stack := [boolToU32 (tag ≤ 2)] } := by
  simp only [byteEvalInstrs, byteEvalInstr, heff0, hldTag, setAt, beq_self_eq_true, ↓reduceIte]

/-- Standalone evaluation of loading cache entry word 0 (`ce`) and comparing `ce == e`. -/
private theorem eval_loop_load_c0 (env : ModuleEnv) (locs2 gls1 : Nat → UInt32) (mem : ByteMem)
    (caddr ce e : UInt32) (hl3 : locs2 3 = e) (hl5 : locs2 5 = caddr)
    (hldC0 : mem.load32 caddr = some ce) :
    byteEvalInstrs env 12 [.i32Load 2 0, .localGet 3, .i32Eq, .localGet 5]
      { locals := locs2, globals := gls1, mem := mem, stack := [caddr] } =
      .ok .normal { locals := locs2, globals := gls1, mem := mem, stack := [caddr, boolToU32 (ce == e)] } := by
  simp only [byteEvalInstrs, byteEvalInstr, eff_add_zero, hldC0, hl3, hl5]

/-- Standalone evaluation of loading cache entry word 1 (`cm`) and computing `hitCond`. -/
private theorem eval_loop_load_c4 (env : ModuleEnv) (locs2 gls1 : Nat → UInt32) (mem : ByteMem)
    (caddr ce e cm maxDecl : UInt32) (hl1 : locs2 1 = maxDecl)
    (heff4 : effectiveAddr caddr 4 = some (caddr + 4))
    (hldC4 : mem.load32 (caddr + 4) = some cm) :
    byteEvalInstrs env 12 [.i32Load 2 4, .localGet 1, .i32LeU, .i32And]
      { locals := locs2, globals := gls1, mem := mem, stack := [caddr, boolToU32 (ce == e)] } =
      .ok .normal { locals := locs2, globals := gls1, mem := mem,
                    stack := [boolToU32 (ce == e) &&& boolToU32 (cm ≤ maxDecl)] } := by
  simp only [byteEvalInstrs, byteEvalInstr, heff4, hldC4, hl1]

/-- Standalone evaluation of the 12-instruction cache-address calculation prefix (when `¬(tag ≤ 2)`). -/
private theorem eval_caddr_prefix (env : ModuleEnv) (locsTag gls1 : Nat → UInt32) (mem : ByteMem)
    (e tag : UInt32) (hl3 : locsTag 3 = e) (hgt2 : ¬(tag ≤ 2)) :
    byteEvalInstrs env 15
      [.brIf 0, .i32Const 0x38400000,
       .localGet 3, .i32Const 0x9E3779B1, .i32Mul, .i32Const 0x7FFFF, .i32And,
       .i32Const 3, .i32Shl, .i32Add, .localSet 5, .localGet 5]
      { locals := locsTag, globals := gls1, mem := mem, stack := [boolToU32 (tag ≤ 2)] } =
      .ok .normal { locals := setAt locsTag 5 (parCacheAddr e), globals := gls1, mem := mem, stack := [parCacheAddr e] } := by
  simp only [byteEvalInstrs, byteEvalInstr, hgt2, decide_false, boolToU32_ne_zero, Bool.false_eq_true, ↓reduceIte,
    hl3, setAt, beq_self_eq_true, parCacheAddr]

/-- Single-iteration soundness of `parExprDeclsLtLoopBody` (606-byte real bytecode). -/
private theorem par_loop_body_step {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {root maxDecl spBase : UInt32} {S : UInt32 → Prop} {fuel : Nat} {st : ByteState}
    {ctrl : Control} {st' : ByteState}
    (hinv : ParLoopInv E root maxDecl spBase S st)
    (hev : byteEvalInstrs env fuel parExprDeclsLtLoopBody st = .ok ctrl st') :
    (ctrl = .br 1 ∧ AllDeclsLt E maxDecl root ∧ CacheValid E st'.mem ∧
      st'.locals 2 = spBase ∧ st'.stack = []) ∨
    (ctrl = .br 0 ∧ ∃ S', ParLoopInv E root maxDecl spBase S' st') ∨
    ctrl = .br 2 := by
  rcases st with ⟨locs, gls, mem, stk⟩
  have hstk0 := hinv.stk_empty; dsimp only at hstk0; subst hstk0
  have hlocMax := hinv.loc_max; have hlocSp := hinv.loc_spBase
  have hspBaseLe := hinv.spBase_le; have hspLim := hinv.sp_le_lim
  have hspAl := hinv.sp_align; have hspBaseGe := hinv.spBase_ge; have hspBaseAl := hinv.spBase_al
  dsimp only at hlocMax hlocSp hspBaseLe hspLim hspAl
  let sp := gls Deep.GlobalId.g_sp_b
  have hspEqG : sp = gls Deep.GlobalId.g_sp_b := rfl
  rw [← hspEqG] at hspBaseLe hspLim hspAl
  -- 1. Check `g_sp_b ≤ sp_base` -> `br_if 1` (`$done`)
  have hpre0 := eval_loop_hdr_check env locs gls mem spBase hlocSp
  have hbodySplit : byteEvalInstrs env fuel
      ([.globalGet Deep.GlobalId.g_sp_b, .localGet 2, .i32LeU] ++
        (.brIf 1 ::
          [.globalGet Deep.GlobalId.g_sp_b, .i32Const 4, .i32Sub, .globalSet Deep.GlobalId.g_sp_b,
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
           .localGet 5, .localGet 1, .i32Store 2 4] ++
          parLoopTagsAll))
      { locals := locs, globals := gls, mem := mem, stack := [] } = .ok ctrl st' := hev
  obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre0 hbodySplit
  by_cases hdone : sp ≤ spBase
  · -- Exits via `br_if 1` -> `.br 1` (`$done`)!
    have hdetDone : byteEvalInstrs env 5 [.brIf 1]
        { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (gls Deep.GlobalId.g_sp_b ≤ spBase)] } =
        .ok (.br 1) { locals := locs, globals := gls, mem := mem, stack := [] } := by
      have ht : decide (gls Deep.GlobalId.g_sp_b ≤ spBase) = true := decide_eq_true hdone
      rw [ht]; rfl
    rcases byteEvalInstrs_append_elim (xs := [.brIf 1]) h1 with ⟨_, hbr⟩ | ⟨_, _, _, hbr, _⟩
    · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hbr hdetDone
      obtain ⟨hall, hcv⟩ := parLoopInv_done hinv hdone
      exact Or.inl ⟨rfl, hall, hcv, hlocSp, rfl⟩
    · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetDone; cases hc
  · -- `spBase < sp`: pop `e = mem.read32 (sp - 4)`
    have hltSp : spBase.toNat < sp.toNat := by
      have hnotle : ¬(sp.toNat ≤ spBase.toNat) := fun h => hdone (UInt32.le_iff_toNat_le.mpr h)
      omega
    have hsp4 : (sp - 4).toNat = sp.toNat - 4 := by
      have h4 : (4 : UInt32).toNat = 4 := rfl
      rw [UInt32.toNat_sub_of_le sp 4 (UInt32.le_iff_toNat_le.mpr (by omega)), h4]
    let gls1 := setAt gls Deep.GlobalId.g_sp_b (sp - 4)
    have hprePop := eval_loop_pop_sp env locs gls mem spBase hdone
    obtain ⟨f2, _, h2⟩ := byteEvalInstrs_det_prefix hprePop h1
    cases hldE : mem.load32 (sp - 4) with
    | none =>
      exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero (sp - 4)) hldE h2)
    | some e =>
      have heEq : e = mem.read32 (sp - 4) := by
        unfold ByteMem.load32 at hldE; split at hldE <;> cases hldE; rfl
      have heOnStk : OnStack spBase sp mem e :=
        ⟨sp - 4, by omega, by omega, by omega, heEq.symm⟩
      have hstk0 := hinv.stk_seg0; dsimp only at hstk0; rw [← hspEqG] at hstk0
      have heSeg0 : e.toNat < 0x015FFFF0 := hstk0 e heOnStk
      have hstkSeg0Pop : ∀ y, OnStack spBase (sp - 4) mem y → y.toNat < 0x015FFFF0 := by
        intro y ⟨a, hlo, hhi, hal, hrd⟩
        exact hstk0 y ⟨a, hlo, by omega, hal, hrd⟩
      let locs1 := setAt locs 3 e
      have hpreE := eval_loop_load_e env locs gls1 mem (sp - 4) e hldE
      obtain ⟨f3, _, h3⟩ := byteEvalInstrs_det_prefix hpreE h2
      by_cases he0 : e = 0
      · -- `e = 0`: `br_if 0` fires -> continues loop with same `S`!
        subst he0
        have hdet0 : byteEvalInstrs env 5 [.brIf 0]
            { locals := locs1, globals := gls1, mem := mem, stack := [boolToU32 ((0 : UInt32) == 0)] } =
            .ok (.br 0) { locals := locs1, globals := gls1, mem := mem, stack := [] } := rfl
        rcases byteEvalInstrs_append_elim (xs := [.brIf 0]) h3 with ⟨_, hbr⟩ | ⟨_, _, _, hbr, _⟩
        · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hbr hdet0
          right; left; refine ⟨rfl, S, ?_⟩
          refine {
            spBase_ge := hspBaseGe
            spBase_al := hspBaseAl
            spBase_le := by simp [gls1, setAt]; omega
            sp_le_lim := by simp [gls1, setAt]; omega
            sp_align := by simp [gls1, setAt]; omega
            loc_max := by simp [locs1, setAt, hlocMax]
            loc_spBase := by simp [locs1, setAt, hlocSp]
            loc_nat_d := by simp [locs1, setAt]; exact hinv.loc_nat_d
            loc_str_d := by simp [locs1, setAt]; exact hinv.loc_str_d
            stk_empty := rfl
            expr_mem := hinv.expr_mem
            seg0_closed := hinv.seg0_closed
            stk_seg0 := by simpa [gls1, setAt] using hstkSeg0Pop
            cache_inv := hinv.cache_inv
            root_cov := by
              rcases hinv.root_cov with rfl | hst | hS | hall
              · exact Or.inl rfl
              · rcases onStack_pop hspBaseGe hltSp hspAl hst with hst1 | hr0
                · exact Or.inr (Or.inl (by simpa [gls1, setAt] using hst1))
                · exact Or.inl (hr0.trans heEq.symm)
              · exact Or.inr (Or.inr (Or.inl hS))
              · exact Or.inr (Or.inr (Or.inr hall))
            s_node := hinv.s_node
            s_closed := by
              intro x y hSx hxy
              rcases hinv.s_closed x y hSx hxy with rfl | hst | hSy | hall
              · exact Or.inl rfl
              · rcases onStack_pop hspBaseGe hltSp hspAl hst with hst1 | hy0
                · exact Or.inr (Or.inl (by simpa [gls1, setAt] using hst1))
                · exact Or.inl (hy0.trans heEq.symm)
              · exact Or.inr (Or.inr (Or.inl hSy))
              · exact Or.inr (Or.inr (Or.inr hall))
          }
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
      · -- `e ≠ 0`: compute `eoff = e <<< 5` (local 4) and load `tag = E.tag e` (local 6)
        let eoff : UInt32 := e <<< (5 &&& 31)
        let locsEoff := setAt locs1 4 eoff
        have hpreEoff := eval_loop_eoff env locs1 gls1 mem e (by simp [locs1, setAt]) he0
        obtain ⟨f3a, _, h3a⟩ := byteEvalInstrs_det_prefix hpreEoff h3
        have heff0 : effectiveAddr eoff 0x06800000 = some ((0x06800000 : UInt32) + eoff) :=
          eff_exprSeg0 heSeg0 (by decide) (by decide)
        cases hldTag : mem.load32 ((0x06800000 : UInt32) + eoff) with
        | none =>
          exact False.elim (byteEvalInstrs_load32_none_absurd heff0 hldTag h3a)
        | some tag =>
          have htagEq : tag = E.tag e := by
            unfold ByteMem.load32 at hldTag; split at hldTag <;> cases hldTag
            exact (hinv.expr_mem e heSeg0).1
          let locsTag := setAt locsEoff 6 tag
          have hpreTag := eval_loop_load_tag env locsEoff gls1 mem eoff tag heff0 hldTag
          obtain ⟨f3b, _, h3b⟩ := byteEvalInstrs_det_prefix hpreTag h3a
          by_cases hleaf : tag ≤ 2
          · -- Fast leaf skip: `tag ∈ {0, 1, 2}` (BVar, FVar, Sort) has no Consts and no children!
            have htagLe2 : (E.tag e).toNat ≤ 2 := by
              rw [← htagEq]; exact UInt32.le_iff_toNat_le.mp hleaf
            have hdetLeaf : byteEvalInstrs env 5 [.brIf 0]
                { locals := locsTag, globals := gls1, mem := mem, stack := [boolToU32 (tag ≤ 2)] } =
                .ok (.br 0) { locals := locsTag, globals := gls1, mem := mem, stack := [] } := by
              have ht : decide (tag ≤ 2) = true := decide_eq_true hleaf
              rw [ht]; rfl
            rcases byteEvalInstrs_append_elim (xs := [.brIf 0]) h3b with ⟨_, hbr⟩ | ⟨_, _, _, hbr, _⟩
            · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hbr hdetLeaf
              right; left; refine ⟨rfl, fun z => S z ∨ z = e, ?_⟩
              have hcacheExt : CacheInv E maxDecl (fun z => S z ∨ z = e) mem := by
                intro x hx hne
                rcases hinv.cache_inv x hx hne with hall | ⟨hm, hSx⟩
                · exact Or.inl hall
                · exact Or.inr ⟨hm, Or.inl hSx⟩
              exact mk_next_inv hinv
                (fun y hy => by
                  rcases onStack_pop hspBaseGe hltSp hspAl hy with hy1 | hye
                  · exact Or.inl (by simpa [gls1, setAt] using hy1)
                  · exact Or.inr (hye.trans heEq.symm))
                (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
                (by simp [gls1, setAt]; omega)
                (by simp [locsTag, locsEoff, locs1, setAt, hlocMax])
                (by simp [locsTag, locsEoff, locs1, setAt, hlocSp])
                (by simp [locsTag, locsEoff, locs1, setAt]; exact hinv.loc_nat_d)
                (by simp [locsTag, locsEoff, locs1, setAt]; exact hinv.loc_str_d)
                rfl hinv.expr_mem (by simpa [gls1, setAt] using hstkSeg0Pop) hcacheExt
                ⟨fun ht => by rw [ht] at htagLe2; exact absurd htagLe2 (by decide),
                 fun ht => by rw [ht] at htagLe2; exact absurd htagLe2 (by decide),
                 fun ht => by rw [ht] at htagLe2; exact absurd htagLe2 (by decide),
                 fun ht => by rw [ht] at htagLe2; exact absurd htagLe2 (by decide)⟩
                (fun y hxy => by
                  rcases hxy with ⟨_, ⟨h4, _⟩ | ⟨h56, _⟩ | ⟨h7, _⟩ | ⟨h10, _⟩ | ⟨h11, _⟩⟩
                  · rw [h4] at htagLe2; exact absurd htagLe2 (by decide)
                  · rcases h56 with h | h <;> rw [h] at htagLe2 <;> exact absurd htagLe2 (by decide)
                  · rw [h7] at htagLe2; exact absurd htagLe2 (by decide)
                  · rw [h10] at htagLe2; exact absurd htagLe2 (by decide)
                  · rw [h11] at htagLe2; exact absurd htagLe2 (by decide))
            · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetLeaf; cases hc
          · -- `tag > 2`: compute `caddr = parCacheAddr e` and check cache hit
            let caddr := parCacheAddr e
            let locs2 := setAt locsTag 5 caddr
            have hpreCaddr := eval_caddr_prefix env locsTag gls1 mem e tag
              (by simp [locsTag, locsEoff, locs1, setAt]) hleaf
            obtain ⟨f4, _, h4⟩ := byteEvalInstrs_det_prefix hpreCaddr h3b
            cases hldC0 : mem.load32 caddr with
            | none =>
              exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero caddr) hldC0 h4)
            | some ce =>
              have hceEq : ce = mem.read32 caddr := by unfold ByteMem.load32 at hldC0; split at hldC0 <;> cases hldC0; rfl
              have hcb : caddr.toNat + 8 ≤ 0x38800000 := (parCacheAddr_bounds e).2.1
              have heff4 : effectiveAddr caddr 4 = some (caddr + 4) := by
                rw [← u32_add4_comm]; exact eff_add_four (by omega)
              have hpreC1 := eval_loop_load_c0 env locs2 gls1 mem caddr ce e
                (by simp only [locs2, locsTag, locsEoff, locs1, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte])
                (by simp only [locs2, setAt, beq_self_eq_true, ↓reduceIte])
                hldC0
              obtain ⟨f5, _, h5⟩ := byteEvalInstrs_det_prefix hpreC1 h4
              cases hldC4 : mem.load32 (caddr + 4) with
              | none =>
                exact False.elim (byteEvalInstrs_load32_none_absurd heff4 hldC4 h5)
              | some cm =>
                have hcmEq : cm = mem.read32 (caddr + 4) := by unfold ByteMem.load32 at hldC4; split at hldC4 <;> cases hldC4; rfl
                have hpreHit := eval_loop_load_c4 env locs2 gls1 mem caddr ce e cm maxDecl
                  (by simp only [locs2, locsTag, locsEoff, locs1, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hlocMax])
                  heff4 hldC4
                obtain ⟨f6, _, h6⟩ := byteEvalInstrs_det_prefix hpreHit h5
                rcases byteEvalInstrs_ifEmpty_elim h6 with ⟨hhit, f7, _, hbrHit⟩ | ⟨_, f7, _, hmiss⟩
                · -- Cache hit! `ce == e` and `cm ≤ maxDecl` -> `br 1` exits `if` as `.br 0` (`$lp`)!
                  have hboth : ce = e ∧ cm ≤ maxDecl := by
                    cases h1b : (ce == e) <;> cases h2b : decide (cm ≤ maxDecl) <;> simp [h1b, h2b, boolToU32] at hhit
                    exact ⟨beq_iff_eq.mp h1b, of_decide_eq_true h2b⟩
                  have heCov : S e ∨ AllDeclsLt E maxDecl e := by
                    rcases hinv.cache_inv e (hceEq.symm.trans hboth.1) he0 with hall | ⟨_, hSe⟩
                    · exact Or.inr (AllDeclsLt.mono (hcmEq ▸ hboth.2) hall)
                    · exact Or.inl hSe
                  rcases hbrHit with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
                  · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc
                  · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc
                  · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc
                  · obtain ⟨hc, rfl⟩ := byteEvalInstrs_br_elim hb; cases hc
                    right; left; refine ⟨rfl, S, ?_⟩
                    refine {
                      spBase_ge := hspBaseGe
                      spBase_al := hspBaseAl
                      spBase_le := by simp [gls1, setAt]; omega
                      sp_le_lim := by simp [gls1, setAt]; omega
                      sp_align := by simp [gls1, setAt]; omega
                      loc_max := by simp [locs2, locsTag, locsEoff, locs1, setAt, hlocMax]
                      loc_spBase := by simp [locs2, locsTag, locsEoff, locs1, setAt, hlocSp]
                      loc_nat_d := by simp [locs2, locsTag, locsEoff, locs1, setAt]; exact hinv.loc_nat_d
                      loc_str_d := by simp [locs2, locsTag, locsEoff, locs1, setAt]; exact hinv.loc_str_d
                      stk_empty := rfl
                      expr_mem := hinv.expr_mem
                      seg0_closed := hinv.seg0_closed
                      stk_seg0 := by simpa [gls1, setAt] using hstkSeg0Pop
                      cache_inv := hinv.cache_inv
                      root_cov := by
                        rcases hinv.root_cov with rfl | hst | hS | hall
                        · exact Or.inl rfl
                        · rcases onStack_pop hspBaseGe hltSp hspAl hst with hst1 | hre
                          · exact Or.inr (Or.inl (by simpa [gls1, setAt] using hst1))
                          · rw [hre, ← heEq]; rcases heCov with hSe | hallE
                            · exact Or.inr (Or.inr (Or.inl hSe))
                            · exact Or.inr (Or.inr (Or.inr hallE))
                        · exact Or.inr (Or.inr (Or.inl hS))
                        · exact Or.inr (Or.inr (Or.inr hall))
                      s_node := hinv.s_node
                      s_closed := by
                        intro x y hSx hxy
                        rcases hinv.s_closed x y hSx hxy with rfl | hst | hSy | hall
                        · exact Or.inl rfl
                        · rcases onStack_pop hspBaseGe hltSp hspAl hst with hst1 | hye
                          · exact Or.inr (Or.inl (by simpa [gls1, setAt] using hst1))
                          · rw [hye, ← heEq]; rcases heCov with hSe | hallE
                            · exact Or.inr (Or.inr (Or.inl hSe))
                            · exact Or.inr (Or.inr (Or.inr hallE))
                        · exact Or.inr (Or.inr (Or.inl hSy))
                        · exact Or.inr (Or.inr (Or.inr hall))
                    }
                · -- Cache miss! Delegate to `par_loop_cache_miss`
                  exact par_loop_cache_miss (locs2 := locs2) H hinv hltSp hsp4 heEq he0 heSeg0
                    (by simp only [locs2, locsTag, locsEoff, locs1, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hlocMax])
                    (by simp only [locs2, locsTag, locsEoff, locs1, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hlocSp])
                    (by simp only [locs2, locsTag, locsEoff, locs1, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte])
                    (by simp only [locs2, locsTag, locsEoff, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, eoff])
                    (by simp only [locs2, setAt, beq_self_eq_true, ↓reduceIte, caddr])
                    (by simp only [locs2, locsTag, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, htagEq])
                    (by simp only [locs2, locsTag, locsEoff, locs1, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hinv.loc_nat_d)
                    (by simp only [locs2, locsTag, locsEoff, locs1, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hinv.loc_str_d)
                    hmiss

/-- Arbitrary-fuel soundness of the `$par_expr_decls_lt` loop by induction on `fuel`. -/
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
-- 9. Direct Real-Bytecode Discharge of `$env_find` (func 232, 123 bytes)
-- =============================================================================

/-- Pure functional specification of `$chk_name_hash` (func 223) over `ByteMem`. -/
def parChkNameHash (mem : ByteMem) (nm : UInt32) : UInt32 :=
  (mem.read32 ((0x0200000C : UInt32) + (nm <<< 4)) ^^^ nm) * 0x9E3779B1

/-- Pure functional specification of `$env_find` linear probing over `ByteMem`. -/
def parEnvFindProbe (mem : ByteMem) (mask nm : UInt32) (slot : UInt32) : Nat → UInt32
  | 0 => 0
  | k + 1 =>
    let did := mem.read32 ((0x34800000 : UInt32) + (slot <<< 2))
    if did == 0 then 0
    else if mem.read32 (((0x32800000 : UInt32) + (did <<< 6)) + 4) == nm then did
    else parEnvFindProbe mem mask nm ((slot + 1) &&& mask) k

/-- Pure functional specification of `$env_find` (func 232) over `ByteMem`. -/
def parEnvFindMem (gls : Nat → UInt32) (mem : ByteMem) (nm : UInt32) : UInt32 :=
  if gls 5 ≤ 1 then 0
  else
    let mask := gls 40
    parEnvFindProbe mem mask nm (parChkNameHash mem nm &&& mask) (mask.toNat + 1)

private def parChkDeclAddrInstrs : List Instr :=
  [.i32Const 0x32800000, .localGet 0, .i32Const 6, .i32Shl, .i32Add]

private def parChkNameHashInstrs : List Instr :=
  [.i32Const 0x0200000C, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0,
   .localSet 1, .localGet 1, .localGet 0, .i32Xor, .i32Const 0x9E3779B1, .i32Mul]

private def parEnvFindLoopBody : List Instr :=
  [.localGet 3, .localGet 1, .i32GtU, .brIf 1,
   .i32Const 0x34800000, .localGet 2, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 4,
   .localGet 4, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 4, .call 213, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 5,
   .localGet 5, .localGet 0, .i32Eq, .ifElse .empty [.localGet 4, .ret] [],
   .localGet 2, .i32Const 1, .i32Add, .localGet 1, .i32And, .localSet 2,
   .localGet 3, .i32Const 1, .i32Add, .localSet 3,
   .br 0]

private def parEnvFindInstrs : List Instr :=
  [.globalGet 5, .i32Const 1, .i32LeU,
   .ifElse .empty [.i32Const 0xFFFF, .globalSet 40, .i32Const 0, .ret] [],
   .globalGet 40, .localSet 1,
   .localGet 0, .call 214, .localGet 1, .i32And, .localSet 2,
   .i32Const 0, .localSet 3,
   .block .empty [.loop .empty parEnvFindLoopBody],
   .i32Const 0]

theorem decode_par_chk_decl_addr :
    Decode.decodeBody Generated.Vertical.rawBody_chk_decl_addr = some ⟨0, parChkDeclAddrInstrs⟩ := rfl

theorem decode_par_chk_name_hash :
    Decode.decodeBody Generated.Vertical.rawBody_chk_name_hash = some ⟨1, parChkNameHashInstrs⟩ := rfl

theorem decode_par_env_find :
    Decode.decodeBody Generated.Vertical.rawBody_env_find = some ⟨5, parEnvFindInstrs⟩ := rfl

private theorem eval_par_chk_decl_addr {env : ModuleEnv} {f : Nat} {did : UInt32}
    {gls : Nat → UInt32} {mem : ByteMem} {c : Control} {st' : ByteState}
    (h : byteEvalInstrs env f parChkDeclAddrInstrs
      { locals := initLocals [did], globals := gls, mem := mem, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [(0x32800000 : UInt32) + (did <<< 6)] ∧
    st'.globals = gls ∧ st'.mem = mem := by
  unfold parChkDeclAddrInstrs at h
  cases f with | zero => simp [byteEvalInstrs] at h | succ f1 =>
  cases f1 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f2 =>
  cases f2 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f3 =>
  cases f3 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f4 =>
  cases f4 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f5 =>
  cases f5 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f6 =>
  simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
    Option.getD_some] at h
  cases h
  have h6 : ((6 : UInt32) &&& 31) = 6 := by decide
  rw [h6]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem eval_par_chk_name_hash {env : ModuleEnv} {f : Nat} {nm : UInt32}
    {gls : Nat → UInt32} {mem : ByteMem} {c : Control} {st' : ByteState}
    (h : byteEvalInstrs env f parChkNameHashInstrs
      { locals := initLocals [nm], globals := gls, mem := mem, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [parChkNameHash mem nm] ∧
    st'.globals = gls ∧ st'.mem = mem := by
  unfold parChkNameHashInstrs at h
  cases f with | zero => simp [byteEvalInstrs] at h | succ f1 =>
  cases f1 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f2 =>
  cases f2 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f3 =>
  cases f3 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f4 =>
  cases f4 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f5 =>
  cases f5 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f6 =>
  cases f6 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f7 =>
  simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
    Option.getD_some, show ((4 : UInt32) &&& 31) = 4 by decide, eff_add_zero] at h
  cases hld : mem.load32 ((0x0200000C : UInt32) + (nm <<< 4)) with
  | none => rw [hld] at h; cases h
  | some hv =>
    rw [hld] at h
    have hveq : hv = mem.read32 ((0x0200000C : UInt32) + (nm <<< 4)) := by
      unfold ByteMem.load32 at hld; split at hld <;> cases hld; rfl
    subst hveq
    cases f7 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f8 =>
    cases f8 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f9 =>
    cases f9 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f10 =>
    cases f10 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f11 =>
    cases f11 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f12 =>
    cases f12 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f13 =>
    simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, ↓reduceIte,
      show (0 == 1) = false by decide, Bool.false_eq_true] at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem eval_par_env_find_loop {env : ModuleEnv}
    (henv222 : env 213 = some { numParams := 1, numResults := 1, rawBytes := Generated.Vertical.rawBody_chk_decl_addr })
    (gls : Nat → UInt32) (mem : ByteMem) (nm mask : UInt32)
    (hmaskLt : mask.toNat < 2 ^ 32 - 1) :
    ∀ (f : Nat) (locs : Nat → UInt32) (c : Control) (st' : ByteState),
      locs 0 = nm →
      locs 1 = mask →
      (locs 3).toNat ≤ mask.toNat + 1 →
      byteEvalInstr env f (.loop .empty parEnvFindLoopBody)
        { locals := locs, globals := gls, mem := mem, stack := [] } = .ok c st' →
      st'.globals = gls ∧ st'.mem = mem ∧
      ((c = .br 0 ∧ st'.stack = [] ∧
        parEnvFindProbe mem mask nm (locs 2) (mask.toNat + 1 - (locs 3).toNat) = 0) ∨
       (c = .ret ∧
        st'.stack = [parEnvFindProbe mem mask nm (locs 2) (mask.toNat + 1 - (locs 3).toNat)])) := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ h; simp [byteEvalInstr] at h
  | succ f ih =>
    intro locs c st' hl0 hl1 hle h
    simp only [byteEvalInstr] at h
    cases hb : byteEvalInstrs env f parEnvFindLoopBody
        { locals := locs, globals := gls, mem := mem, stack := [] } with
    | trap _ => rw [hb] at h; cases h
    | ok cb stb =>
      rw [hb] at h
      by_cases hgt : mask < locs 3
      · have hdet : byteEvalInstrs env 10 parEnvFindLoopBody
            { locals := locs, globals := gls, mem := mem, stack := [] } =
            .ok (.br 1) { locals := locs, globals := gls, mem := mem, stack := [] } := by
          unfold parEnvFindLoopBody
          simp [byteEvalInstrs, byteEvalInstr, hl1, hgt, boolToU32]
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hdet hb
        cases h
        have hrem : mask.toNat + 1 - (locs 3).toNat = 0 := by
          change mask.toNat < (locs 3).toNat at hgt; omega
        rw [hrem]
        exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · have hleP : (locs 3).toNat ≤ mask.toNat := by
          have : ¬(mask.toNat < (locs 3).toNat) := hgt; omega
        have hrem : mask.toNat + 1 - (locs 3).toNat = (mask.toNat - (locs 3).toNat) + 1 := by omega
        have h2m : ((2 : UInt32) &&& 31) = 2 := by decide
        have hpre1 : byteEvalInstrs env 20 [
            .localGet 3, .localGet 1, .i32GtU, .brIf 1,
            .i32Const 0x34800000, .localGet 2, .i32Const 2, .i32Shl, .i32Add]
            { locals := locs, globals := gls, mem := mem, stack := [] } =
            .ok .normal ⟨locs, gls, mem, [(0x34800000 : UInt32) + (locs 2 <<< 2)]⟩ := by
          simp [byteEvalInstrs, byteEvalInstr, hl1, hgt, boolToU32, h2m]
        obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre1 hb
        cases hld1 : mem.load32 ((0x34800000 : UInt32) + (locs 2 <<< 2)) with
        | none =>
          exact absurd h1 (byteEvalInstrs_load32_none_absurd (eff_add_zero _) hld1)
        | some did =>
          have hdidEq : mem.read32 ((0x34800000 : UInt32) + (locs 2 <<< 2)) = did := by
            unfold ByteMem.load32 at hld1; split at hld1 <;> cases hld1; rfl
          by_cases hdid0 : did = 0
          · have hdet : byteEvalInstrs env 15 (
                .i32Load 2 0 :: .localSet 4 :: .localGet 4 :: .i32Eqz ::
                .ifElse .empty [.i32Const 0, .ret] [] ::
                [.localGet 4, .call 213, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 5,
                 .localGet 5, .localGet 0, .i32Eq, .ifElse .empty [.localGet 4, .ret] [],
                 .localGet 2, .i32Const 1, .i32Add, .localGet 1, .i32And, .localSet 2,
                 .localGet 3, .i32Const 1, .i32Add, .localSet 3, .br 0])
                { locals := locs, globals := gls, mem := mem, stack := [(0x34800000 : UInt32) + (locs 2 <<< 2)] } =
                .ok .ret { locals := setAt locs 4 0, globals := gls, mem := mem, stack := [0] } := by
              simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld1, hdid0, setAt, boolToU32]
            obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hdet h1
            cases h
            rw [hrem]; simp [parEnvFindProbe, hdidEq, hdid0]
          · have hdidF : (did == 0) = false := beq_false_of_ne hdid0
            let locs4 := setAt locs 4 did
            have hpre2 : byteEvalInstrs env 15 [
                .i32Load 2 0, .localSet 4, .localGet 4, .i32Eqz,
                .ifElse .empty [.i32Const 0, .ret] [], .localGet 4]
                { locals := locs, globals := gls, mem := mem, stack := [(0x34800000 : UInt32) + (locs 2 <<< 2)] } =
                .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [did] } := by
              simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld1, locs4, setAt, hdidF, boolToU32]
            obtain ⟨f2, _, h2⟩ := byteEvalInstrs_det_prefix hpre2 h1
            obtain ⟨f3, st222, _, hc222, h3⟩ := byteEvalInstrs_call_cons_elim h2
            obtain ⟨_, _, spec222, body222, _, _, _, res222, _, _, henv', hdec', hpop', _, hev222, ht222, hst222⟩ :=
              byteEvalInstr_call_elim hc222
            rw [henv222] at henv'; cases henv'
            rw [decode_par_chk_decl_addr] at hdec'; cases hdec'
            simp only [popArgs, List.nil_append] at hpop'; cases hpop'
            obtain ⟨rfl, hs222, hg222, hm222⟩ := eval_par_chk_decl_addr hev222
            rw [hs222] at ht222; simp only [takeResults, Option.some.injEq] at ht222; subst ht222
            rw [hst222, hg222, hm222] at h3
            have hpre3 : byteEvalInstrs env 10 [.i32Const 4, .i32Add]
                ⟨locs4, gls, mem, [(0x32800000 : UInt32) + (did <<< 6)]⟩ =
                .ok .normal ⟨locs4, gls, mem, [((0x32800000 : UInt32) + (did <<< 6)) + 4]⟩ := by
              simp [byteEvalInstrs, byteEvalInstr]
            obtain ⟨f4, _, h4⟩ := byteEvalInstrs_det_prefix hpre3 h3
            cases hld2 : mem.load32 (((0x32800000 : UInt32) + (did <<< 6)) + 4) with
            | none =>
              exact absurd h4 (byteEvalInstrs_load32_none_absurd (eff_add_zero _) hld2)
            | some dname =>
              have hdnameEq : mem.read32 (((0x32800000 : UInt32) + (did <<< 6)) + 4) = dname := by
                unfold ByteMem.load32 at hld2; split at hld2 <;> cases hld2; rfl
              by_cases hdn : dname = nm
              · have hdet : byteEvalInstrs env 20 [
                    .i32Load 2 0, .localSet 5, .localGet 5, .localGet 0, .i32Eq,
                    .ifElse .empty [.localGet 4, .ret] [],
                    .localGet 2, .i32Const 1, .i32Add, .localGet 1, .i32And, .localSet 2,
                    .localGet 3, .i32Const 1, .i32Add, .localSet 3, .br 0]
                    ⟨locs4, gls, mem, [((0x32800000 : UInt32) + (did <<< 6)) + 4]⟩ =
                    .ok .ret { locals := setAt locs4 5 dname, globals := gls, mem := mem, stack := [did] } := by
                  simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld2, locs4, setAt, hl0, hdn, boolToU32]
                obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hdet h4
                cases h
                rw [hrem]
                simp [parEnvFindProbe, hdidEq, hdidF, hdnameEq, hdn]
              · have hdnF : (dname == nm) = false := beq_false_of_ne hdn
                let locsNext := setAt (setAt (setAt locs4 5 dname) 2 ((locs 2 + 1) &&& mask)) 3 (locs 3 + 1)
                have hdet : byteEvalInstrs env 35 [
                    .i32Load 2 0, .localSet 5, .localGet 5, .localGet 0, .i32Eq,
                    .ifElse .empty [.localGet 4, .ret] [],
                    .localGet 2, .i32Const 1, .i32Add, .localGet 1, .i32And, .localSet 2,
                    .localGet 3, .i32Const 1, .i32Add, .localSet 3, .br 0]
                    ⟨locs4, gls, mem, [((0x32800000 : UInt32) + (did <<< 6)) + 4]⟩ =
                    .ok (.br 0) { locals := locsNext, globals := gls, mem := mem, stack := [] } := by
                  simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld2, locsNext, locs4, setAt,
                    hl0, hl1, hdnF, boolToU32]
                obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hdet h4
                have hloc3' : (locs 3 + 1).toNat = (locs 3).toNat + 1 := by
                  rw [UInt32.toNat_add]; have h1 : (1 : UInt32).toNat = 1 := rfl
                  rw [h1, Nat.mod_eq_of_lt (by omega)]
                have hih := ih locsNext c st'
                  (by simp [locsNext, locs4, setAt, hl0])
                  (by simp [locsNext, locs4, setAt, hl1])
                  (by simp [locsNext, setAt, hloc3']; omega)
                  h
                have hsub : mask.toNat + 1 - (locs 3 + 1).toNat = mask.toNat - (locs 3).toNat := by
                  rw [hloc3']; omega
                simp only [locsNext, setAt, beq_self_eq_true, show (2 == 3) = false by decide,
                  Bool.false_eq_true, ↓reduceIte, hsub] at hih
                rw [hrem]
                simp only [parEnvFindProbe, hdidEq, hdidF, hdnameEq, hdnF, Bool.false_eq_true, ↓reduceIte]
                exact hih

private theorem byteEvalInstrs_block_loop_const0_elim {env : ModuleEnv} {fuel : Nat}
    {body : List Instr} {st : ByteState} {cc : Control} {resSt : ByteState}
    (h : byteEvalInstrs env fuel [.block .empty [.loop .empty body], .i32Const 0] st = .ok cc resSt) :
    ∃ f cl stl,
      byteEvalInstr env f (.loop .empty body) st = .ok cl stl ∧
      ((cl = .br 0 ∧ cc = .normal ∧ resSt = { stl with stack := 0 :: stl.stack }) ∨
       (cl = .ret ∧ cc = .ret ∧ resSt = stl) ∨
       (cl = .normal ∧ cc = .normal ∧ resSt = { stl with stack := 0 :: stl.stack }) ∨
       (∃ d, cl = .br (d + 1) ∧ cc = .br d ∧ resSt = stl)) := by
  cases fuel with | zero => simp [byteEvalInstrs] at h | succ f1 =>
  cases f1 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f2 =>
  cases f2 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f3 =>
  simp only [byteEvalInstrs, byteEvalInstr] at h
  cases hlp : byteEvalInstr env f3 (.loop .empty body) st with
  | trap _ => rw [hlp] at h; cases h
  | ok cl stl =>
    rw [hlp] at h
    cases cl with
    | normal =>
      cases f3 with
      | zero => simp [byteEvalInstrs, byteEvalInstr] at h
      | succ _ =>
        simp only [byteEvalInstrs, byteEvalInstr] at h; cases h
        exact ⟨_, .normal, stl, hlp, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
    | ret =>
      cases h
      exact ⟨f3, .ret, resSt, hlp, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    | br d =>
      cases d with
      | zero =>
        cases h
        exact ⟨f3, .br 0, stl, hlp, Or.inl ⟨rfl, rfl, rfl⟩⟩
      | succ d' =>
        cases h
        exact ⟨f3, .br (d' + 1), resSt, hlp, Or.inr (Or.inr (Or.inr ⟨d', rfl, rfl, rfl⟩))⟩

private theorem eval_env_find_pre2 {env : ModuleEnv} {locs1 gls : Nat → UInt32} {mem : ByteMem}
    {h mask : UInt32} (hl1 : locs1 1 = mask) :
    byteEvalInstrs env 8 [.localGet 1, .i32And, .localSet 2, .i32Const 0, .localSet 3]
      { locals := locs1, globals := gls, mem := mem, stack := [h] } =
      .ok .normal { locals := setAt (setAt locs1 2 (h &&& mask)) 3 0, globals := gls, mem := mem, stack := [] } := by
  simp only [byteEvalInstrs, byteEvalInstr, hl1]

/--
  **Real-Bytecode Discharge of `$env_find` (func 232, 123 bytes)** over `ByteMem`:
  Whenever `env` maps `232 ↦ rawBody_env_find`, `223 ↦ rawBody_chk_name_hash`,
  `222 ↦ rawBody_chk_decl_addr`, `1 < (gls 5).toNat ∨ gls 40 = 0xFFFF`, and `(gls 40).toNat < 2^32 - 1`,
  executing `.call Deep.FuncId.env_find` NEVER modifies globals or memory and returns
  `parEnvFindMem gls mem nm`!
-/
theorem eval_env_find_bytecode_sound {env : ModuleEnv}
    (henv222 : env 213 = some { numParams := 1, numResults := 1, rawBytes := Generated.Vertical.rawBody_chk_decl_addr })
    (henv223 : env 214 = some { numParams := 1, numResults := 1, rawBytes := Generated.Vertical.rawBody_chk_name_hash })
    (henv232 : env Deep.FuncId.env_find = some { numParams := 1, numResults := 1, rawBytes := Generated.Vertical.rawBody_env_find })
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem} {nm : UInt32}
    {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hgInit : 1 < (gls 5).toNat ∨ gls 40 = 0xFFFF)
    (hmaskLt : (gls 40).toNat < 2 ^ 32 - 1)
    (hcall : byteEvalInstr env fuel (.call Deep.FuncId.env_find)
      { locals := locs, globals := gls, mem := mem, stack := nm :: rest } = .ok ctrl st') :
    ctrl = .normal ∧
    st' = { locals := locs, globals := gls, mem := mem, stack := parEnvFindMem gls mem nm :: rest } := by
  obtain ⟨rfl, fsub, spec, body, _, _, cc, resSt, rv, _, henv, hdec, hpop, hcc, hev, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv232] at henv; cases henv
  rw [decode_par_env_find] at hdec; cases hdec
  simp only [popArgs, List.nil_append] at hpop; cases hpop
  by_cases hle1 : gls 5 ≤ 1
  · have hdet : byteEvalInstrs env 15 parEnvFindInstrs
        { locals := initLocals [nm], globals := gls, mem := mem, stack := [] } =
        .ok .ret { locals := initLocals [nm], globals := setAt gls 40 0xFFFF, mem := mem, stack := [0] } := by
      unfold parEnvFindInstrs
      simp [byteEvalInstrs, byteEvalInstr, hle1, boolToU32]
    obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdet hev
    simp only [takeResults, Option.some.injEq] at htake; subst htake
    have hg40 : gls 40 = 0xFFFF := by
      rcases hgInit with hgt | h40
      · have : (gls 5).toNat ≤ 1 := hle1; omega
      · exact h40
    have hset : setAt gls 40 0xFFFF = gls := by
      funext i; unfold setAt
      by_cases hi : i = 40
      · subst hi; simp [hg40]
      · simp [beq_false_of_ne hi]
    rw [hstEq, hset]; unfold parEnvFindMem; simp [hle1]
  · let locs1 := setAt (initLocals [nm]) 1 (gls 40)
    have hpre1 : byteEvalInstrs env 18 [
        .globalGet 5, .i32Const 1, .i32LeU,
        .ifElse .empty [.i32Const 0xFFFF, .globalSet 40, .i32Const 0, .ret] [],
        .globalGet 40, .localSet 1, .localGet 0]
        { locals := initLocals [nm], globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := locs1, globals := gls, mem := mem, stack := [nm] } := by
      simp [byteEvalInstrs, byteEvalInstr, hle1, boolToU32, locs1, setAt, initLocals, List.getD]
    obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre1 hev
    obtain ⟨f2, st223, _, hc223, h2⟩ := byteEvalInstrs_call_cons_elim h1
    obtain ⟨_, _, spec223, body223, _, _, _, res223, _, _, henv', hdec', hpop', _, hev223, ht223, hst223⟩ :=
      byteEvalInstr_call_elim hc223
    rw [henv223] at henv'; cases henv'
    rw [decode_par_chk_name_hash] at hdec'; cases hdec'
    simp only [popArgs, List.nil_append] at hpop'; cases hpop'
    obtain ⟨rfl, hs223, hg223, hm223⟩ := eval_par_chk_name_hash hev223
    rw [hs223] at ht223; simp only [takeResults, Option.some.injEq] at ht223; subst ht223
    rw [hst223, hg223, hm223] at h2
    let locs3 := setAt (setAt locs1 2 (parChkNameHash mem nm &&& gls 40)) 3 0
    have hpre2 : byteEvalInstrs env 8 [
        .localGet 1, .i32And, .localSet 2, .i32Const 0, .localSet 3]
        { locals := locs1, globals := gls, mem := mem, stack := [parChkNameHash mem nm] } =
        .ok .normal { locals := locs3, globals := gls, mem := mem, stack := [] } :=
      eval_env_find_pre2 (by simp [locs1, setAt])
    obtain ⟨f3, _, h3⟩ := byteEvalInstrs_det_prefix hpre2 h2
    obtain ⟨f6, cl, stl, hlp, hres⟩ := byteEvalInstrs_block_loop_const0_elim h3
    have hloop := eval_par_env_find_loop henv222 gls mem nm (gls 40) hmaskLt f6 locs3 cl stl
      (by simp [locs3, locs1, setAt, initLocals, List.getD])
      (by simp [locs3, locs1, setAt])
      (by simp [locs3, setAt])
      hlp
    obtain ⟨hgl, hml, hcase⟩ := hloop
    have hloc2 : locs3 2 = parChkNameHash mem nm &&& gls 40 := by simp [locs3, setAt]
    have hloc3 : (locs3 3).toNat = 0 := by simp [locs3, setAt]
    rw [hloc2, hloc3, Nat.sub_zero] at hcase
    rcases hcase with ⟨rfl, hstkl, hpr0⟩ | ⟨rfl, hstkl⟩
    · rcases hres with ⟨_, _, rfl⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, hc, _⟩
      · simp only [hstkl, takeResults, Option.some.injEq] at htake; subst htake
        rw [hstEq, hgl, hml]; unfold parEnvFindMem; simp [hle1, hpr0]
      · cases hc
      · cases hc
      · cases hc
    · rcases hres with ⟨hc, _⟩ | ⟨_, _, rfl⟩ | ⟨hc, _⟩ | ⟨_, hc, _⟩
      · cases hc
      · rw [hstkl] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
        rw [hstEq, hgl, hml]; unfold parEnvFindMem; simp [hle1]
      · cases hc
      · cases hc

end Proofs.ParAcyclicity
