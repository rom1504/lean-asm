import Kernel
import Generated.DeepKernelBytes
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

/-- Exact 3-way byte decomposition of the 569-byte `rawBody_par_expr_decls_lt`:
    - `parPrefixBytes` (546 bytes): locals + setup + `(block $fail (block $done (loop $lp ...)) ... (return 1))`
    - `parMemFillBytes` (16 bytes): `(memory.fill 0x38400000 0 0x00400000)` on `$fail` only
    - `parFailSuffixBytes` (7 bytes): `(global.set $g_sp_b $sp_base) (i32.const 0) end` -/
def parPrefixBytes : List UInt8 := rawBody_par_expr_decls_lt.take 546
def parMemFillBytes : List UInt8 := (rawBody_par_expr_decls_lt.drop 546).take 16
def parFailSuffixBytes : List UInt8 := rawBody_par_expr_decls_lt.drop 562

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

/-- Loop body chunks of `$par_expr_decls_lt`. -/
def parLoopHeader : List Instr := [
  .globalGet Deep.GlobalId.g_sp_b, .localGet 2, .i32LeU, .brIf 1,
  .globalGet Deep.GlobalId.g_sp_b, .i32Const 4, .i32Sub, .globalSet Deep.GlobalId.g_sp_b,
  .globalGet Deep.GlobalId.g_sp_b, .i32Load 2 0, .localSet 4,
  .localGet 4, .i32Eqz, .brIf 0,
  .i32Const 0x38400000,
  .localGet 4, .i32Const 0x9E3779B1, .i32Mul, .i32Const 0x7FFFF, .i32And,
  .i32Const 3, .i32Shl, .i32Add, .localSet 5,
  .localGet 5, .i32Load 2 0, .localGet 4, .i32Eq,
  .localGet 5, .i32Load 2 4, .localGet 1, .i32LeU, .i32And,
  .ifElse .empty [.br 1] [],
  .localGet 5, .localGet 4, .i32Store 2 0,
  .localGet 5, .localGet 1, .i32Store 2 4,
  .localGet 4, .call Deep.FuncId.chk_expr_tag, .localSet 6
]

def parLoopTagConst : List Instr := [
  .localGet 6, .i32Const 3, .i32Eq,
  .ifElse .empty [
    .localGet 4, .call Deep.FuncId.chk_expr_a, .localSet 7,
    .localGet 7, .call Deep.FuncId.env_find, .localSet 8,
    .localGet 8, .i32Eqz, .localGet 8, .localGet 1, .i32GeU, .i32Or,
    .ifElse .empty [.i32Const 2, .localGet 7, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
    .br 1
  ] []
]

def parLoopTagApp : List Instr := [
  .localGet 6, .i32Const 4, .i32Eq,
  .ifElse .empty [
    .localGet 4, .call Deep.FuncId.chk_expr_b, .call Deep.FuncId.chk_spb_push, .i32Eqz,
    .ifElse .empty [.br 4] [],
    .localGet 4, .call Deep.FuncId.chk_expr_a, .call Deep.FuncId.chk_spb_push, .i32Eqz,
    .ifElse .empty [.br 4] [],
    .br 1
  ] []
]

def parLoopTagLamForall : List Instr := [
  .localGet 6, .i32Const 5, .i32Eq, .localGet 6, .i32Const 6, .i32Eq, .i32Or,
  .ifElse .empty [
    .localGet 4, .call Deep.FuncId.chk_expr_c, .call Deep.FuncId.chk_spb_push, .i32Eqz,
    .ifElse .empty [.br 4] [],
    .localGet 4, .call Deep.FuncId.chk_expr_b, .call Deep.FuncId.chk_spb_push, .i32Eqz,
    .ifElse .empty [.br 4] [],
    .br 1
  ] []
]

def parLoopTagLet : List Instr := [
  .localGet 6, .i32Const 7, .i32Eq,
  .ifElse .empty [
    .localGet 4, .call Deep.FuncId.chk_expr_d, .call Deep.FuncId.chk_spb_push, .i32Eqz,
    .ifElse .empty [.br 4] [],
    .localGet 4, .call Deep.FuncId.chk_expr_c, .call Deep.FuncId.chk_spb_push, .i32Eqz,
    .ifElse .empty [.br 4] [],
    .localGet 4, .call Deep.FuncId.chk_expr_b, .call Deep.FuncId.chk_spb_push, .i32Eqz,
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
    .ifElse .empty [.i32Const 2, .localGet 4, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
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
    .ifElse .empty [.i32Const 2, .localGet 4, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
    .br 1
  ] []
]

def parLoopTagProj : List Instr := [
  .localGet 6, .i32Const 10, .i32Eq,
  .ifElse .empty [
    .localGet 4, .call Deep.FuncId.chk_expr_a, .localSet 7,
    .localGet 7, .call Deep.FuncId.env_find, .localSet 8,
    .localGet 8, .i32Eqz, .localGet 8, .localGet 1, .i32GeU, .i32Or,
    .ifElse .empty [.i32Const 2, .localGet 7, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
    .localGet 4, .call Deep.FuncId.chk_expr_c, .call Deep.FuncId.chk_spb_push, .i32Eqz,
    .ifElse .empty [.br 4] [],
    .br 1
  ] []
]

def parLoopTagMData : List Instr := [
  .localGet 6, .i32Const 11, .i32Eq,
  .ifElse .empty [
    .localGet 4, .call Deep.FuncId.chk_expr_a, .call Deep.FuncId.chk_spb_push, .i32Eqz,
    .ifElse .empty [.br 4] [],
    .br 1
  ] []
]

def parLoopTagsAll : List Instr :=
  parLoopTagConst ++ parLoopTagApp ++ parLoopTagLamForall ++
  parLoopTagLet ++ parLoopTagLitNat ++ parLoopTagLitStr ++ parLoopTagProj ++
  parLoopTagMData ++ [.br 0]

def parExprDeclsLtLoopBody : List Instr :=
  parLoopHeader ++ parLoopTagsAll

def parExprDeclsLtPrefixInstrs : List Instr := [
  .localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
  .globalGet Deep.GlobalId.g_sp_b, .localSet 2,
  .globalGet Deep.GlobalId.g_par_decl_epoch, .localSet 3,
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
/-- Exact decoded AST of the 546-byte traversal & `return 1` prefix of `$par_expr_decls_lt` (proved by `rfl`). -/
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
def OnStack (spBase sp : UInt32) (mem : Mem) (e : UInt32) : Prop :=
  ∃ a : UInt32, spBase.toNat ≤ a.toNat ∧ a.toNat < sp.toNat ∧
    (a.toNat - spBase.toNat) % 4 = 0 ∧ mem.read32 a = e

/-- Soundness of the monotonic DAG cache `[0x38400000 .. 0x387FFFF8]` relative to
    an in-flight closed set `S` (initially `fun _ => False`). -/
def CacheInv (E : ExprGraph) (maxDecl : UInt32) (S : UInt32 → Prop) (mem : Mem) : Prop :=
  ∀ e : UInt32, mem.read32 (parCacheAddr e) = e → e ≠ 0 →
    AllDeclsLt E (mem.read32 (parCacheAddr e + 4)) e ∨
    (mem.read32 (parCacheAddr e + 4) = maxDecl ∧ S e)

/-- Global cache soundness predicate (between calls to `$par_expr_decls_lt`):
    every cached `(e, m)` entry with `e ≠ 0` genuinely satisfies `AllDeclsLt E m e`. -/
def CacheValid (E : ExprGraph) (mem : Mem) : Prop :=
  ∀ e : UInt32, mem.read32 (parCacheAddr e) = e → e ≠ 0 →
    AllDeclsLt E (mem.read32 (parCacheAddr e + 4)) e

theorem CacheValid.toCacheInv {E : ExprGraph} {maxDecl : UInt32} {mem : Mem}
    (h : CacheValid E mem) : CacheInv E maxDecl (fun _ => False) mem :=
  fun e he hne => Or.inl (h e he hne)

private theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h

/-- Writing `(e, maxDecl)` into `parCacheAddr e` preserves `CacheInv` when extending `S` with `e`. -/
theorem cacheInv_write_pair {E : ExprGraph} {maxDecl e : UInt32} {S : UInt32 → Prop}
    {mem mem1 mem2 : Mem}
    (hinv : CacheInv E maxDecl S mem)
    (hs1 : mem.store32 (parCacheAddr e) e = some mem1)
    (hs2 : mem1.store32 (parCacheAddr e + 4) maxDecl = some mem2) :
    CacheInv E maxDecl (fun z => S z ∨ z = e) mem2 := by
  unfold Mem.store32 at hs1 hs2
  split at hs1 <;> try cases hs1
  split at hs2 <;> try cases hs2
  intro x hx hne
  dsimp only at hx ⊢
  have hne4 : (parCacheAddr x == parCacheAddr e + 4) = false :=
    beq_eq_false_iff_ne.mpr (parCacheAddr_ne_add4 x e)
  rw [hne4] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx
  by_cases hslot : parCacheAddr x = parCacheAddr e
  · have hbeq : (parCacheAddr x == parCacheAddr e) = true := beq_iff_eq.mpr hslot
    rw [hbeq] at hx; simp only [↓reduceIte] at hx
    have hbeq4 : (parCacheAddr x + 4 == parCacheAddr e + 4) = true := by rw [hslot]; exact beq_self_eq_true _
    simp only [hbeq4, ↓reduceIte]
    exact Or.inr ⟨trivial, Or.inr hx.symm⟩
  · have hbeq : (parCacheAddr x == parCacheAddr e) = false := beq_eq_false_iff_ne.mpr hslot
    rw [hbeq] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx
    have hne4' : parCacheAddr x + 4 ≠ parCacheAddr e + 4 := by
      intro heq
      have h1 := parCacheAddr_add4_toNat x
      have h2 := parCacheAddr_add4_toNat e
      have h3 := congrArg UInt32.toNat heq
      exact hslot (u32_eq_of_toNat_eq (by omega))
    have hbeq4 : (parCacheAddr x + 4 == parCacheAddr e + 4) = false := beq_eq_false_iff_ne.mpr hne4'
    have hne40 : (parCacheAddr x + 4 == parCacheAddr e) = false :=
      beq_eq_false_iff_ne.mpr (Ne.symm (parCacheAddr_ne_add4 e x))
    simp only [hbeq4, hne40, Bool.false_eq_true, ↓reduceIte]
    rcases hinv x hx hne with hall | ⟨hm, hSx⟩
    · exact Or.inl hall
    · exact Or.inr ⟨hm, Or.inl hSx⟩

-- =============================================================================
-- 4. Environment Contract & Exact Bytecode Verification of `$chk_spb_push`
-- =============================================================================

/-- Two memories agree on the DAG cache `[0x38400000..0x38800000)` and Work Stack B `[0x3B000000..0x3C000000)`. -/
def MemAgreeCacheAndStack (m1 m2 : Mem) : Prop :=
  ∀ a : UInt32, ((0x38400000 ≤ a.toNat ∧ a.toNat < 0x38800000) ∨
                 (0x3B000000 ≤ a.toNat ∧ a.toNat < 0x3C000000)) →
    m1.read32 a = m2.read32 a

/--
  Module environment contract for `$par_expr_decls_lt`:
  - Uses the EXACT raw Wasm32 bytecode of `$chk_spb_push` (and `$par_expr_decls_lt`).
  - Binds `$chk_expr_tag/a/b/c/d`, `$env_find`, and `$chk_mk_name_u32x2` to the abstract
    `ExprGraph E` while preserving the DAG cache and Work Stack B memory regions.
-/
structure ParEnv (env : ModuleEnv) (E : ExprGraph) : Prop where
  h_spb_push : env Deep.FuncId.chk_spb_push =
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_spb_push }
  h_expr_tag : ∀ fuel locs gls mem e rest ctrl st',
    evalInstr env fuel (.call Deep.FuncId.chk_expr_tag)
      { locals := locs, globals := gls, mem := mem, stack := e :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st' = { locals := locs, globals := gls, mem := mem, stack := E.tag e :: rest }
  h_expr_a : ∀ fuel locs gls mem e rest ctrl st',
    evalInstr env fuel (.call Deep.FuncId.chk_expr_a)
      { locals := locs, globals := gls, mem := mem, stack := e :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st' = { locals := locs, globals := gls, mem := mem, stack := E.a e :: rest }
  h_expr_b : ∀ fuel locs gls mem e rest ctrl st',
    evalInstr env fuel (.call Deep.FuncId.chk_expr_b)
      { locals := locs, globals := gls, mem := mem, stack := e :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st' = { locals := locs, globals := gls, mem := mem, stack := E.b e :: rest }
  h_expr_c : ∀ fuel locs gls mem e rest ctrl st',
    evalInstr env fuel (.call Deep.FuncId.chk_expr_c)
      { locals := locs, globals := gls, mem := mem, stack := e :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st' = { locals := locs, globals := gls, mem := mem, stack := E.c e :: rest }
  h_expr_d : ∀ fuel locs gls mem e rest ctrl st',
    evalInstr env fuel (.call Deep.FuncId.chk_expr_d)
      { locals := locs, globals := gls, mem := mem, stack := e :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st' = { locals := locs, globals := gls, mem := mem, stack := E.d e :: rest }
  h_env_find : ∀ fuel locs gls mem nm rest ctrl st',
    evalInstr env fuel (.call Deep.FuncId.env_find)
      { locals := locs, globals := gls, mem := mem, stack := nm :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st' = { locals := locs, globals := gls, mem := mem, stack := E.envFind nm :: rest }
  h_mk_name_nat : ∀ fuel locs gls mem rest ctrl st',
    evalInstr env fuel (.call Deep.FuncId.chk_mk_name_u32x2)
      { locals := locs, globals := gls, mem := mem, stack := 3 :: 0 :: 0x0074614E :: 0 :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st'.locals = locs ∧ st'.stack = E.natName :: rest ∧
    st'.globals Deep.GlobalId.g_sp_b = gls Deep.GlobalId.g_sp_b ∧
    MemAgreeCacheAndStack mem st'.mem
  h_mk_name_str : ∀ fuel locs gls mem rest ctrl st',
    evalInstr env fuel (.call Deep.FuncId.chk_mk_name_u32x2)
      { locals := locs, globals := gls, mem := mem, stack := 6 :: 0x0000676E :: 0x69727453 :: 0 :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st'.locals = locs ∧ st'.stack = E.strName :: rest ∧
    st'.globals Deep.GlobalId.g_sp_b = gls Deep.GlobalId.g_sp_b ∧
    MemAgreeCacheAndStack mem st'.mem

private theorem evalInstrs_const_ret_elim' {env : ModuleEnv} {fuel : Nat} {v : UInt32} {st : State}
    {ctrl : Control} {st' : State}
    (h : evalInstrs env fuel [.i32Const v, .ret] st = .ok ctrl st') :
    ctrl = .ret ∧ st' = { st with stack := v :: st.stack } := by
  have h1 : ∀ f, evalInstr env (f + 1) (.i32Const v) st = .ok .normal { st with stack := v :: st.stack } :=
    fun _ => rfl
  obtain ⟨f, _, h2⟩ := evalInstrs_step h1 h
  cases f with
  | zero => simp [evalInstrs, evalInstr] at h2
  | succ _ => simp [evalInstrs, evalInstr] at h2; exact ⟨h2.1.symm, h2.2.symm⟩

/-- Arbitrary-fuel soundness of the real `$chk_spb_push` Wasm32 bytecode (47 bytes):
    when it returns `r ≠ 0`, `r = 1`, `sp < 0x3BFFFFF0`, `mem.store32 sp v = some st'.mem`,
    and `$g_sp_b` is incremented by 4. -/
theorem eval_chk_spb_push_sound {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : Mem} {v : UInt32} {rest : List UInt32}
    {ctrl : Control} {st' : State}
    (h : evalInstr env fuel (.call Deep.FuncId.chk_spb_push)
      { locals := locs, globals := gls, mem := mem, stack := v :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ r : UInt32, st'.stack = r :: rest ∧
      (r ≠ 0 →
        (gls Deep.GlobalId.g_sp_b).toNat < 0x3BFFFFF0 ∧
        mem.store32 (gls Deep.GlobalId.g_sp_b) v = some st'.mem ∧
        st'.globals = setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b + 4)) := by
  obtain ⟨rfl, f, spec, body, args, callerStack, ctrlC, resSt, retVals,
    _, henv, hdec, hpop, hctrlC, hev, htake, rfl⟩ := evalInstr_call_elim h
  rw [H.h_spb_push] at henv; cases henv
  rw [decode_chk_spb_push] at hdec; cases hdec
  simp only [popArgs, List.nil_append] at hpop; cases hpop
  let sp := gls Deep.GlobalId.g_sp_b
  let locs1 := setAt (initLocals [v]) 1 sp
  have hpre : evalInstrs env 12 [.globalGet Deep.GlobalId.g_sp_b, .localSet 1, .localGet 1, .i32Const 0x3BFFFFF0, .i32GeU]
      { locals := initLocals [v], globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs1, globals := gls, mem := mem, stack := [boolToU32 (0x3BFFFFF0 ≤ sp)] } := by
    simp [evalInstrs, evalInstr, locs1, setAt, sp]
  obtain ⟨f1, _, h1⟩ := evalInstrs_det_prefix hpre hev
  rcases evalInstrs_ifEmpty_elim h1 with ⟨hovf, f2, _, hthen⟩ | ⟨hnof, f2, _, helse⟩
  · -- Overflow branch: calls `$set_error` and returns `[0]`
    have hpreErr : evalInstrs env 10 [.i32Const 13, .localGet 1, .i32Const 0]
        { locals := locs1, globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := locs1, globals := gls, mem := mem, stack := [0, sp, 13] } := by
      simp [evalInstrs, evalInstr, locs1, setAt]
    have hretZero : ∀ {cb stb},
        evalInstrs env f2 [.i32Const 13, .localGet 1, .i32Const 0, .call Generated.FuncId.set_error, .i32Const 0, .ret]
          { locals := locs1, globals := gls, mem := mem, stack := [] } = .ok cb stb →
        cb = .ret ∧ takeResults 1 stb.stack = some [0] := by
      intro cb stb hb
      obtain ⟨f3, _, h3⟩ := evalInstrs_det_prefix hpreErr hb
      obtain ⟨f4, stE, _, _, h4⟩ := evalInstrs_call_cons_elim h3
      obtain ⟨rfl, rfl⟩ := evalInstrs_const_ret_elim' h4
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
      have htrap : ∀ f, evalInstrs env f [.localGet 1, .localGet 0, .i32Store 2 0,
          .localGet 1, .i32Const 4, .i32Add, .globalSet Deep.GlobalId.g_sp_b, .i32Const 1]
          { locals := locs1, globals := gls, mem := mem, stack := [] } ≠ .ok ctrlC resSt := by
        intro f hf
        cases f with | zero => simp [evalInstrs] at hf | succ f1 =>
        cases f1 with | zero => simp [evalInstrs, evalInstr] at hf | succ f2 =>
        cases f2 with | zero => simp [evalInstrs, evalInstr] at hf | succ f3 =>
        cases f3 with | zero => simp [evalInstrs, evalInstr] at hf | succ f4 =>
        simp [evalInstrs, evalInstr, locs1, setAt, initLocals, List.getD, heff, hst] at hf
      exact absurd helse (htrap _)
    | some mem' =>
      have heff : effectiveAddr sp 0 = some sp := by
        unfold effectiveAddr
        have hlt32 : sp.toNat < 2 ^ 32 := sp.toBitVec.isLt
        have h0 : (0 : UInt32).toNat = 0 := rfl
        simp [h0, hlt32]
      have hdet : evalInstrs env 20 [.localGet 1, .localGet 0, .i32Store 2 0,
          .localGet 1, .i32Const 4, .i32Add, .globalSet Deep.GlobalId.g_sp_b, .i32Const 1]
          { locals := locs1, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs1, globals := setAt gls Deep.GlobalId.g_sp_b (sp + 4),
                        mem := mem', stack := [1] } := by
        simp [evalInstrs, evalInstr, locs1, setAt, initLocals, List.getD, heff, hst]
      obtain ⟨rfl, rfl⟩ := evalInstrs_det helse hdet
      simp only [takeResults, Option.some.injEq] at htake; subst htake
      exact ⟨rfl, rfl, 1, rfl, fun _ => ⟨hlt, rfl, rfl⟩⟩

-- =============================================================================
-- 5. Stack/Cache Preservation & Reusable Step-Inversion Helpers
-- =============================================================================

private theorem boolToU32_ne_zero (b : Bool) : (boolToU32 b != 0) = b := by
  cases b <;> rfl

private theorem eff_add_zero (x : UInt32) : effectiveAddr x 0 = some x := by
  unfold effectiveAddr
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have h0 : (0 : UInt32).toNat = 0 := rfl
  simp [h0, hx]

private theorem eff_add_four {x : UInt32} (hx : x.toNat + 4 < 2 ^ 32) :
    effectiveAddr x 4 = some (4 + x) := by
  unfold effectiveAddr
  have h4 : (4 : UInt32).toNat = 4 := rfl
  simp [h4, Nat.add_comm 4 x.toNat, hx]

private theorem u32_add4_comm (x : UInt32) : (4 : UInt32) + x = x + 4 := UInt32.add_comm 4 x

private theorem onStack_pop {spBase sp : UInt32} {mem : Mem} {y : UInt32}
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

private theorem onStack_push_old {spBase sp v : UInt32} {mem mem' : Mem} {y : UInt32}
    (hle : spBase.toNat ≤ sp.toNat) (hlim : sp.toNat < 0x3BFFFFF0)
    (hst : mem.store32 sp v = some mem')
    (h : OnStack spBase sp mem y) :
    OnStack spBase (sp + 4) mem' y := by
  unfold Mem.store32 at hst; split at hst <;> try cases hst
  obtain ⟨a, hlo, hhi, hal, hrd⟩ := h
  have hsp4 : (sp + 4).toNat = sp.toNat + 4 := by
    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
    rw [h4, Nat.mod_eq_of_lt (by omega)]
  have hne : a ≠ sp := fun heq => by subst heq; omega
  have hbeqF : (a == sp) = false := beq_eq_false_iff_ne.mpr hne
  refine ⟨a, hlo, by omega, hal, ?_⟩
  dsimp only; rw [hbeqF]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hrd

private theorem onStack_push_new {spBase sp v : UInt32} {mem mem' : Mem}
    (hle : spBase.toNat ≤ sp.toNat) (hlim : sp.toNat < 0x3BFFFFF0)
    (halign : (sp.toNat - spBase.toNat) % 4 = 0)
    (hst : mem.store32 sp v = some mem') :
    OnStack spBase (sp + 4) mem' v := by
  unfold Mem.store32 at hst; split at hst <;> try cases hst
  have hsp4 : (sp + 4).toNat = sp.toNat + 4 := by
    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
    rw [h4, Nat.mod_eq_of_lt (by omega)]
  refine ⟨sp, hle, by omega, halign, ?_⟩
  dsimp only; simp

private theorem cacheInv_of_store_spb {E : ExprGraph} {maxDecl sp v : UInt32} {S : UInt32 → Prop}
    {mem mem' : Mem}
    (hsp : 0x3B000000 ≤ sp.toNat)
    (hst : mem.store32 sp v = some mem')
    (hinv : CacheInv E maxDecl S mem) :
    CacheInv E maxDecl S mem' := by
  unfold Mem.store32 at hst; split at hst <;> try cases hst
  intro e he hne
  have ⟨hne0, hne4⟩ := parCacheAddr_ne_spb e sp hsp
  have hb0 : (parCacheAddr e == sp) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne0)
  have hb4 : (parCacheAddr e + 4 == sp) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne4)
  dsimp only at he ⊢
  rw [hb0] at he; simp only [Bool.false_eq_true, ↓reduceIte] at he
  rw [hb4]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact hinv e he hne

private theorem onStack_of_store_cache {spBase sp e v1 v2 : UInt32} {mem mem1 mem2 : Mem} {y : UInt32}
    (hspBase : 0x3B000000 ≤ spBase.toNat)
    (hs1 : mem.store32 (parCacheAddr e) v1 = some mem1)
    (hs2 : mem1.store32 (parCacheAddr e + 4) v2 = some mem2)
    (h : OnStack spBase sp mem y) :
    OnStack spBase sp mem2 y := by
  unfold Mem.store32 at hs1 hs2
  split at hs1 <;> try cases hs1
  split at hs2 <;> try cases hs2
  obtain ⟨a, hlo, hhi, hal, hrd⟩ := h
  have ⟨hne0, hne4⟩ := parCacheAddr_ne_spb e a (by omega)
  have hb0 : (a == parCacheAddr e) = false := beq_eq_false_iff_ne.mpr hne0
  have hb4 : (a == parCacheAddr e + 4) = false := beq_eq_false_iff_ne.mpr hne4
  refine ⟨a, hlo, hhi, hal, ?_⟩
  dsimp only; rw [hb4, hb0]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hrd

private theorem cacheInv_of_memAgree {E : ExprGraph} {maxDecl : UInt32} {S : UInt32 → Prop}
    {m1 m2 : Mem} (hag : MemAgreeCacheAndStack m1 m2) (hinv : CacheInv E maxDecl S m1) :
    CacheInv E maxDecl S m2 := by
  intro e he hne
  have ⟨hlo, hhi, _⟩ := parCacheAddr_bounds e
  have h4 := parCacheAddr_add4_toNat e
  have ha0 : m1.read32 (parCacheAddr e) = m2.read32 (parCacheAddr e) :=
    hag (parCacheAddr e) (Or.inl ⟨hlo, by omega⟩)
  have ha4 : m1.read32 (parCacheAddr e + 4) = m2.read32 (parCacheAddr e + 4) :=
    hag (parCacheAddr e + 4) (Or.inl ⟨by omega, by omega⟩)
  rw [← ha0] at he; rw [← ha4]
  exact hinv e he hne

private theorem onStack_of_memAgree {spBase sp : UInt32} {m1 m2 : Mem} {y : UInt32}
    (hspBase : 0x3B000000 ≤ spBase.toNat) (hspLim : sp.toNat ≤ 0x3BFFFFF0)
    (hag : MemAgreeCacheAndStack m1 m2) (h : OnStack spBase sp m1 y) :
    OnStack spBase sp m2 y := by
  obtain ⟨a, hlo, hhi, hal, hrd⟩ := h
  have ha : m1.read32 a = m2.read32 a := hag a (Or.inr ⟨by omega, by omega⟩)
  exact ⟨a, hlo, hhi, hal, ha ▸ hrd⟩

/-- Inversion for `evalInstrs` on `[.br d]`. -/
private theorem evalInstrs_br_elim {env : ModuleEnv} {fuel d : Nat} {st : State} {ctrl : Control} {st' : State}
    (h : evalInstrs env fuel [.br d] st = .ok ctrl st') : ctrl = .br d ∧ st' = st := by
  cases fuel with
  | zero => simp [evalInstrs] at h
  | succ f =>
    cases f with
    | zero => simp [evalInstrs, evalInstr] at h
    | succ _ => simp [evalInstrs, evalInstr] at h; exact ⟨h.1.symm, h.2.symm⟩

/-- Inversion for the reusable child-push pattern:
    `[.localGet 4, .call getField, .call chk_spb_push, .i32Eqz, .ifElse .empty [.br 4] []] ++ rest`. -/
private theorem parPushChild_elim {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {getField : Nat} {childFn : UInt32 → UInt32}
    (hfield : ∀ fuel locs gls mem e rest ctrl st',
      evalInstr env fuel (.call getField) { locals := locs, globals := gls, mem := mem, stack := e :: rest } = .ok ctrl st' →
      ctrl = .normal ∧ st' = { locals := locs, globals := gls, mem := mem, stack := childFn e :: rest })
    {fuel : Nat} {rest : List Instr} {st : State} {ctrl : Control} {st' : State}
    (hstk : st.stack = [])
    (h : evalInstrs env fuel
      ([.localGet 4, .call getField, .call Deep.FuncId.chk_spb_push, .i32Eqz,
        .ifElse .empty [.br 4] []] ++ rest) st = .ok ctrl st') :
    ctrl = .br 3 ∨
    ∃ f2 mem', f2 ≤ fuel ∧
      (st.globals Deep.GlobalId.g_sp_b).toNat < 0x3BFFFFF0 ∧
      st.mem.store32 (st.globals Deep.GlobalId.g_sp_b) (childFn (st.locals 4)) = some mem' ∧
      evalInstrs env f2 rest
        { locals := st.locals,
          globals := setAt st.globals Deep.GlobalId.g_sp_b (st.globals Deep.GlobalId.g_sp_b + 4),
          mem := mem', stack := [] } = .ok ctrl st' := by
  rcases st with ⟨locs, gls, mem, stk⟩; dsimp only at hstk; subst hstk
  have hs0 : ∀ f, evalInstr env (f + 1) (.localGet 4) { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem, stack := [locs 4] } := fun _ => rfl
  obtain ⟨f1, rfl, h1⟩ := evalInstrs_step hs0 h
  obtain ⟨f2, st1, hf2, hcF, h2⟩ := evalInstrs_call_cons_elim h1
  obtain ⟨_, rfl⟩ := hfield f2 locs gls mem (locs 4) [] .normal st1 hcF
  obtain ⟨f3, st2, hf3, hcP, h3⟩ := evalInstrs_call_cons_elim h2
  obtain ⟨_, hloc2, r, hstk2, hpush⟩ := eval_chk_spb_push_sound H hcP
  have hsEqz : ∀ f, evalInstr env (f + 1) .i32Eqz st2 =
      .ok .normal { st2 with stack := [boolToU32 (r == 0)] } := by
    intro f; simp [evalInstr, hstk2]
  obtain ⟨f4, rfl, h4⟩ := evalInstrs_step hsEqz h3
  rcases evalInstrs_ifEmpty_elim h4 with ⟨hr0, f5, hf5, hbr⟩ | ⟨hrne, f5, hf5, hcont⟩
  · rcases hbr with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
    · obtain ⟨hc, _⟩ := evalInstrs_br_elim hb; cases hc
    · obtain ⟨hc, _⟩ := evalInstrs_br_elim hb; cases hc
    · obtain ⟨hc, _⟩ := evalInstrs_br_elim hb; cases hc
    · obtain ⟨hc, _⟩ := evalInstrs_br_elim hb; cases hc; exact Or.inl rfl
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
    {dIdx errIdx fuel : Nat} {rest : List Instr} {st : State} {ctrl : Control} {st' : State}
    (hstk : st.stack = [])
    (h : evalInstrs env fuel
      ([.localGet dIdx, .i32Eqz, .localGet dIdx, .localGet 1, .i32GeU, .i32Or,
        .ifElse .empty [.i32Const 2, .localGet errIdx, .localGet 1, .call Generated.FuncId.set_error, .br 4] []] ++ rest)
      st = .ok ctrl st') :
    ctrl = .br 3 ∨
    (0 < (st.locals dIdx).toNat ∧ (st.locals dIdx).toNat < (st.locals 1).toNat ∧
      ∃ f2, f2 ≤ fuel ∧ evalInstrs env f2 rest st = .ok ctrl st') := by
  rcases st with ⟨locs, gls, mem, stk⟩; dsimp only at hstk; subst hstk
  let cond := boolToU32 (locs dIdx == 0) ||| boolToU32 (locs 1 ≤ locs dIdx)
  have hpre : evalInstrs env 15
      [.localGet dIdx, .i32Eqz, .localGet dIdx, .localGet 1, .i32GeU, .i32Or]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem, stack := [cond] } := by
    simp [evalInstrs, evalInstr, cond]
  obtain ⟨f1, hf1, h1⟩ := evalInstrs_det_prefix hpre h
  rcases evalInstrs_ifEmpty_elim h1 with ⟨hc, f2, hf2, hfail⟩ | ⟨hc0, f2, hf2, hcont⟩
  · have hpreErr : evalInstrs env 10 [.i32Const 2, .localGet errIdx, .localGet 1]
        { locals := locs, globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := locs, globals := gls, mem := mem, stack := [locs 1, locs errIdx, 2] } := by
      simp [evalInstrs, evalInstr]
    have hfailBr : ∀ {cb stb},
        evalInstrs env f2 [.i32Const 2, .localGet errIdx, .localGet 1, .call Generated.FuncId.set_error, .br 4]
          { locals := locs, globals := gls, mem := mem, stack := [] } = .ok cb stb →
        cb = .br 4 := by
      intro cb stb hb
      obtain ⟨f3, _, h3⟩ := evalInstrs_det_prefix hpreErr hb
      obtain ⟨f4, stE, _, _, h4⟩ := evalInstrs_call_cons_elim h3
      exact (evalInstrs_br_elim h4).1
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

/-- Worklist + Monotonic DAG Cache loop invariant for `$par_expr_decls_lt`. -/
structure ParLoopInv (E : ExprGraph) (root maxDecl spBase : UInt32)
    (S : UInt32 → Prop) (st : State) : Prop where
  spBase_ge  : 0x3B000000 ≤ spBase.toNat
  spBase_al  : spBase.toNat % 4 = 0
  spBase_le  : spBase.toNat ≤ (st.globals Deep.GlobalId.g_sp_b).toNat
  sp_le_lim  : (st.globals Deep.GlobalId.g_sp_b).toNat ≤ 0x3BFFFFF0
  sp_align   : ((st.globals Deep.GlobalId.g_sp_b).toNat - spBase.toNat) % 4 = 0
  loc_max    : st.locals 1 = maxDecl
  loc_spBase : st.locals 2 = spBase
  loc_nat_d  : st.locals 9 ≠ 0xFFFFFFFF → st.locals 9 = E.envFind E.natName
  loc_str_d  : st.locals 10 ≠ 0xFFFFFFFF → st.locals 10 = E.envFind E.strName
  stk_empty  : st.stack = []
  cache_inv  : CacheInv E maxDecl S st.mem
  root_cov   : root = 0 ∨ OnStack spBase (st.globals Deep.GlobalId.g_sp_b) st.mem root ∨
               S root ∨ AllDeclsLt E maxDecl root
  s_node     : ∀ x, S x → x ≠ 0 → NodeDeclLt E maxDecl x
  s_closed   : ∀ x y, S x → ExprChild E x y →
               y = 0 ∨ OnStack spBase (st.globals Deep.GlobalId.g_sp_b) st.mem y ∨
               S y ∨ AllDeclsLt E maxDecl y

/-- Helper: when the work stack is empty (`g_sp_b ≤ spBase`), `ParLoopInv` immediately implies
    BOTH `AllDeclsLt E maxDecl root` AND `CacheValid E st.mem`! -/
private theorem parLoopInv_done {E : ExprGraph} {root maxDecl spBase : UInt32}
    {S : UInt32 → Prop} {st : State}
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
    {S : UInt32 → Prop} {st0 st1 : State}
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

/-- Helper for tags 8–11 (`LitNat`, `LitStr`, `Proj`, `MData`) + fallback `.br 0`. -/
private theorem par_loop_tags_8_11 {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {root maxDecl spBase e : UInt32} {S : UInt32 → Prop}
    {locs gls locs3 : Nat → UInt32} {mem mem2 : Mem} {f : Nat} {ctrl : Control} {st' : State}
    (hinv : ParLoopInv E root maxDecl spBase S { locals := locs, globals := gls, mem := mem, stack := [] })
    (hltSp : spBase.toNat < (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp4 : (gls Deep.GlobalId.g_sp_b - 4).toNat = (gls Deep.GlobalId.g_sp_b).toNat - 4)
    (hl1 : locs3 1 = maxDecl) (hl2 : locs3 2 = spBase)
    (hl4 : locs3 4 = e) (hl6 : locs3 6 = E.tag e)
    (hl9 : locs3 9 ≠ 0xFFFFFFFF → locs3 9 = E.envFind E.natName)
    (hl10 : locs3 10 ≠ 0xFFFFFFFF → locs3 10 = E.envFind E.strName)
    (hcache2 : CacheInv E maxDecl (fun z => S z ∨ z = e) mem2)
    (hpop2 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b) mem y →
        OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y ∨ y = e)
    (hnt3' : E.tag e ≠ 3) (hnt4' : E.tag e ≠ 4)
    (hnt56' : E.tag e ≠ 5 ∧ E.tag e ≠ 6) (hnt7' : E.tag e ≠ 7)
    (helse7 : evalInstrs env f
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
  rw [← hspEqG] at hspBaseLe hspLim hspAl hltSp hsp4 hpop2 helse7
  let gls1 := setAt gls Deep.GlobalId.g_sp_b (sp - 4)
  let tag := E.tag e
  change evalInstrs env f
    ((((parLoopTagLitNat ++ parLoopTagLitStr) ++ parLoopTagProj) ++ parLoopTagMData) ++ [.br 0])
    { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok ctrl st' at helse7
  have hpreT8 : evalInstrs env 10 [.localGet 6, .i32Const 8, .i32Eq]
      { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
      .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 8)] } := by
    simp [evalInstrs, evalInstr, hl6, tag]
  obtain ⟨f19, _, h19⟩ := evalInstrs_det_prefix hpreT8 helse7
  rcases evalInstrs_ifEmpty_elim h19 with ⟨ht8, f20, _, hthen8⟩ | ⟨hnt8, f20, _, helse8⟩
  · have htag8 : E.tag e = 8 := beq_iff_eq.mp (by cases hb : (tag == 8) <;> simp [hb, boolToU32] at ht8; rfl)
    have hbody8 : ∀ {cb stb},
        evalInstrs env f20 [
          .localGet 9, .i32Const 0xFFFFFFFF, .i32Eq,
          .ifElse .empty [
            .i32Const 0, .i32Const 0x0074614E, .i32Const 0, .i32Const 3,
            .call Deep.FuncId.chk_mk_name_u32x2, .localSet 7,
            .localGet 7, .call Deep.FuncId.env_find, .localSet 9
          ] [],
          .localGet 9, .i32Eqz, .localGet 9, .localGet 1, .i32GeU, .i32Or,
          .ifElse .empty [.i32Const 2, .localGet 4, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
          .br 1
        ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
        cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
      intro cb stb hb
      have hpreN : evalInstrs env 10 [.localGet 9, .i32Const 0xFFFFFFFF, .i32Eq]
          { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
          .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (locs3 9 == 0xFFFFFFFF)] } := by
        simp [evalInstrs, evalInstr]
      obtain ⟨fa1, _, ha1⟩ := evalInstrs_det_prefix hpreN hb
      have hafterNat : ∀ {fK} {stK : State},
          stK.stack = [] →
          stK.globals Deep.GlobalId.g_sp_b = sp - 4 →
          stK.locals 1 = maxDecl → stK.locals 2 = spBase →
          stK.locals 9 = E.envFind E.natName →
          (stK.locals 10 ≠ 0xFFFFFFFF → stK.locals 10 = E.envFind E.strName) →
          MemAgreeCacheAndStack mem2 stK.mem →
          evalInstrs env fK [
            .localGet 9, .i32Eqz, .localGet 9, .localGet 1, .i32GeU, .i32Or,
            .ifElse .empty [.i32Const 2, .localGet 4, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
            .br 1
          ] stK = .ok cb stb →
          cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
        intro fK stK hsk hgk hl1k hl2k hl9k hl10k hag hchk
        rcases parCheckDeclLt_elim (dIdx := 9) (errIdx := 4) hsk hchk with rfl | ⟨hpos, hlt, fK2, _, hbr1⟩
        · exact Or.inl rfl
        · obtain ⟨rfl, rfl⟩ := evalInstrs_br_elim hbr1
          rw [hl9k] at hpos hlt; rw [hl1k] at hlt
          right; refine ⟨rfl, ?_⟩
          exact mk_next_inv hinv
            (fun y hy => by
              rcases hpop2 y hy with hy1 | rfl
              · exact Or.inl (by rw [hgk]; exact onStack_of_memAgree hspBaseGe (by omega) hag hy1)
              · exact Or.inr rfl)
            (by rw [hgk]; omega) (by rw [hgk]; omega) (by rw [hgk]; omega)
            hl1k hl2k (fun _ => hl9k) hl10k hsk (cacheInv_of_memAgree hag hcache2)
            ⟨(fun ht => by rw [htag8] at ht; cases ht), fun _ => ⟨hpos, hlt⟩, (fun ht => by rw [htag8] at ht; cases ht), (fun ht => by rw [htag8] at ht; cases ht)⟩
            (fun y hxy => by unfold ExprChild at hxy; simp [htag8] at hxy)
      rcases evalInstrs_ifEmpty_elim ha1 with ⟨hinit, fa2, _, hmk⟩ | ⟨hnoinit, fa2, _, hskip⟩
      · have hpreMk : evalInstrs env 12 [.i32Const 0, .i32Const 0x0074614E, .i32Const 0, .i32Const 3]
            { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
            .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [3, 0, 0x0074614E, 0] } := rfl
        have hmkRun : ∀ {cm stm},
            evalInstrs env fa2 [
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
          obtain ⟨fm1, _, hm1⟩ := evalInstrs_det_prefix hpreMk hm
          obtain ⟨fm2, stNm, _, hcNm, hm2⟩ := evalInstrs_call_cons_elim hm1
          obtain ⟨_, hlnm, hsnm, hgnm, hagnm⟩ := H.h_mk_name_nat fm2 locs3 gls1 mem2 [] .normal stNm hcNm
          let locs4 := setAt locs3 7 E.natName
          have hpreEnv : evalInstrs env 10 [.localSet 7, .localGet 7] stNm =
              .ok .normal { stNm with locals := locs4, stack := [E.natName] } := by
            rcases stNm with ⟨ln, gn, mn, sn⟩; dsimp only at hlnm hsnm; subst hlnm; subst hsnm
            simp [evalInstrs, evalInstr, locs4, setAt]
          obtain ⟨fm3, _, hm3⟩ := evalInstrs_det_prefix hpreEnv hm2
          obtain ⟨fm4, stEnv, _, hcEnv, hm4⟩ := evalInstrs_call_cons_elim hm3
          obtain ⟨_, rfl⟩ := H.h_env_find fm4 locs4 stNm.globals stNm.mem E.natName [] .normal stEnv hcEnv
          have hdet9 : evalInstrs env 5 [.localSet 9]
              { locals := locs4, globals := stNm.globals, mem := stNm.mem, stack := [E.envFind E.natName] } =
              .ok .normal { locals := setAt locs4 9 (E.envFind E.natName), globals := stNm.globals,
                            mem := stNm.mem, stack := [] } := rfl
          obtain ⟨rfl, rfl⟩ := evalInstrs_det hm4 hdet9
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
        have hnatEq : locs3 9 = E.envFind E.natName := by
          exact hl9 hneFF
        exact hafterNat rfl (by simp [gls1, setAt])
          (by exact hl1)
          (by exact hl2)
          hnatEq (by exact hl10)
          (fun _ _ => rfl) hskip
    rcases hthen8 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
    · rcases hbody8 hb with hc | ⟨hc, _⟩ <;> cases hc
    · rcases hbody8 hb with hc | ⟨hc, _⟩ <;> cases hc
    · rcases hbody8 hb with hc | ⟨hc, _⟩ <;> cases hc
    · rcases hbody8 hb with hc | ⟨hc, hinv'⟩
      · cases hc; exact Or.inr (Or.inr rfl)
      · cases hc; exact Or.inr (Or.inl ⟨rfl, _, hinv'⟩)
  · -- Not tag 8 -> Tag 9: LitStr
    have hnt8' : E.tag e ≠ 8 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 8) <;> simp [hb, boolToU32] at hnt8; rfl)
    have hpreT9 : evalInstrs env 10 [.localGet 6, .i32Const 9, .i32Eq]
        { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
        .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 9)] } := by
      simp [evalInstrs, evalInstr, hl6, tag]
    obtain ⟨f21, _, h21⟩ := evalInstrs_det_prefix hpreT9 helse8
    rcases evalInstrs_ifEmpty_elim h21 with ⟨ht9, f22, _, hthen9⟩ | ⟨hnt9, f22, _, helse9⟩
    · have htag9 : E.tag e = 9 := beq_iff_eq.mp (by cases hb : (tag == 9) <;> simp [hb, boolToU32] at ht9; rfl)
      have hbody9 : ∀ {cb stb},
          evalInstrs env f22 [
            .localGet 10, .i32Const 0xFFFFFFFF, .i32Eq,
            .ifElse .empty [
              .i32Const 0, .i32Const 0x69727453, .i32Const 0x0000676E, .i32Const 6,
              .call Deep.FuncId.chk_mk_name_u32x2, .localSet 7,
              .localGet 7, .call Deep.FuncId.env_find, .localSet 10
            ] [],
            .localGet 10, .i32Eqz, .localGet 10, .localGet 1, .i32GeU, .i32Or,
            .ifElse .empty [.i32Const 2, .localGet 4, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
            .br 1
          ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
          cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
        intro cb stb hb
        have hpreS : evalInstrs env 10 [.localGet 10, .i32Const 0xFFFFFFFF, .i32Eq]
            { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
            .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (locs3 10 == 0xFFFFFFFF)] } := by
          simp [evalInstrs, evalInstr]
        obtain ⟨fa1, _, ha1⟩ := evalInstrs_det_prefix hpreS hb
        have hafterStr : ∀ {fK} {stK : State},
            stK.stack = [] →
            stK.globals Deep.GlobalId.g_sp_b = sp - 4 →
            stK.locals 1 = maxDecl → stK.locals 2 = spBase →
            (stK.locals 9 ≠ 0xFFFFFFFF → stK.locals 9 = E.envFind E.natName) →
            stK.locals 10 = E.envFind E.strName →
            MemAgreeCacheAndStack mem2 stK.mem →
            evalInstrs env fK [
              .localGet 10, .i32Eqz, .localGet 10, .localGet 1, .i32GeU, .i32Or,
              .ifElse .empty [.i32Const 2, .localGet 4, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
              .br 1
            ] stK = .ok cb stb →
            cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
          intro fK stK hsk hgk hl1k hl2k hl9k hl10k hag hchk
          rcases parCheckDeclLt_elim (dIdx := 10) (errIdx := 4) hsk hchk with rfl | ⟨hpos, hlt, fK2, _, hbr1⟩
          · exact Or.inl rfl
          · obtain ⟨rfl, rfl⟩ := evalInstrs_br_elim hbr1
            rw [hl10k] at hpos hlt; rw [hl1k] at hlt
            right; refine ⟨rfl, ?_⟩
            exact mk_next_inv hinv
              (fun y hy => by
                rcases hpop2 y hy with hy1 | rfl
                · exact Or.inl (by rw [hgk]; exact onStack_of_memAgree hspBaseGe (by omega) hag hy1)
                · exact Or.inr rfl)
              (by rw [hgk]; omega) (by rw [hgk]; omega) (by rw [hgk]; omega)
              hl1k hl2k hl9k (fun _ => hl10k) hsk (cacheInv_of_memAgree hag hcache2)
              ⟨(fun ht => by rw [htag9] at ht; cases ht), (fun ht => by rw [htag9] at ht; cases ht), fun _ => ⟨hpos, hlt⟩, (fun ht => by rw [htag9] at ht; cases ht)⟩
              (fun y hxy => by unfold ExprChild at hxy; simp [htag9] at hxy)
        rcases evalInstrs_ifEmpty_elim ha1 with ⟨hinit, fa2, _, hmk⟩ | ⟨hnoinit, fa2, _, hskip⟩
        · have hpreMk : evalInstrs env 12 [.i32Const 0, .i32Const 0x69727453, .i32Const 0x0000676E, .i32Const 6]
              { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
              .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [6, 0x0000676E, 0x69727453, 0] } := rfl
          have hmkRun : ∀ {cm stm},
              evalInstrs env fa2 [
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
            obtain ⟨fm1, _, hm1⟩ := evalInstrs_det_prefix hpreMk hm
            obtain ⟨fm2, stNm, _, hcNm, hm2⟩ := evalInstrs_call_cons_elim hm1
            obtain ⟨_, hlnm, hsnm, hgnm, hagnm⟩ := H.h_mk_name_str fm2 locs3 gls1 mem2 [] .normal stNm hcNm
            let locs4 := setAt locs3 7 E.strName
            have hpreEnv : evalInstrs env 10 [.localSet 7, .localGet 7] stNm =
                .ok .normal { stNm with locals := locs4, stack := [E.strName] } := by
              rcases stNm with ⟨ln, gn, mn, sn⟩; dsimp only at hlnm hsnm; subst hlnm; subst hsnm
              simp [evalInstrs, evalInstr, locs4, setAt]
            obtain ⟨fm3, _, hm3⟩ := evalInstrs_det_prefix hpreEnv hm2
            obtain ⟨fm4, stEnv, _, hcEnv, hm4⟩ := evalInstrs_call_cons_elim hm3
            obtain ⟨_, rfl⟩ := H.h_env_find fm4 locs4 stNm.globals stNm.mem E.strName [] .normal stEnv hcEnv
            have hdet10 : evalInstrs env 5 [.localSet 10]
                { locals := locs4, globals := stNm.globals, mem := stNm.mem, stack := [E.envFind E.strName] } =
                .ok .normal { locals := setAt locs4 10 (E.envFind E.strName), globals := stNm.globals,
                              mem := stNm.mem, stack := [] } := rfl
            obtain ⟨rfl, rfl⟩ := evalInstrs_det hm4 hdet10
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
          have hstrEq : locs3 10 = E.envFind E.strName := by
            exact hl10 hneFF
          exact hafterStr rfl (by simp [gls1, setAt])
            (by exact hl1)
            (by exact hl2)
            (by exact hl9)
            hstrEq (fun _ _ => rfl) hskip
      rcases hthen9 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
      · rcases hbody9 hb with hc | ⟨hc, _⟩ <;> cases hc
      · rcases hbody9 hb with hc | ⟨hc, _⟩ <;> cases hc
      · rcases hbody9 hb with hc | ⟨hc, _⟩ <;> cases hc
      · rcases hbody9 hb with hc | ⟨hc, hinv'⟩
        · cases hc; exact Or.inr (Or.inr rfl)
        · cases hc; exact Or.inr (Or.inl ⟨rfl, _, hinv'⟩)
    · -- Not tag 9 -> Tag 10: Proj
      have hnt9' : E.tag e ≠ 9 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 9) <;> simp [hb, boolToU32] at hnt9; rfl)
      have hpreT10 : evalInstrs env 10 [.localGet 6, .i32Const 10, .i32Eq]
          { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
          .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 10)] } := by
        simp [evalInstrs, evalInstr, hl6, tag]
      obtain ⟨f23, _, h23⟩ := evalInstrs_det_prefix hpreT10 helse9
      rcases evalInstrs_ifEmpty_elim h23 with ⟨ht10, f24, _, hthen10⟩ | ⟨hnt10, f24, _, helse10⟩
      · have htag10 : E.tag e = 10 := beq_iff_eq.mp (by cases hb : (tag == 10) <;> simp [hb, boolToU32] at ht10; rfl)
        have hbody10 : ∀ {cb stb},
            evalInstrs env f24 [
              .localGet 4, .call Deep.FuncId.chk_expr_a, .localSet 7,
              .localGet 7, .call Deep.FuncId.env_find, .localSet 8,
              .localGet 8, .i32Eqz, .localGet 8, .localGet 1, .i32GeU, .i32Or,
              .ifElse .empty [.i32Const 2, .localGet 7, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
              .localGet 4, .call Deep.FuncId.chk_expr_c, .call Deep.FuncId.chk_spb_push, .i32Eqz,
              .ifElse .empty [.br 4] [], .br 1
            ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
            cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
          intro cb stb hb
          have hsA : ∀ f, evalInstr env (f + 1) (.localGet 4) { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
              .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [e] } := by
            intro f; simp [evalInstr, hl4]
          obtain ⟨fa1, _, ha1⟩ := evalInstrs_step hsA hb
          obtain ⟨fa2, stA, _, hcA, ha2⟩ := evalInstrs_call_cons_elim ha1
          obtain ⟨_, rfl⟩ := H.h_expr_a fa2 locs3 gls1 mem2 e [] .normal stA hcA
          let locs4 := setAt locs3 7 (E.a e)
          have hpreF : evalInstrs env 10 [.localSet 7, .localGet 7]
              { locals := locs3, globals := gls1, mem := mem2, stack := [E.a e] } =
              .ok .normal { locals := locs4, globals := gls1, mem := mem2, stack := [E.a e] } := by
            simp [evalInstrs, evalInstr, locs4, setAt]
          obtain ⟨fa3, _, ha3⟩ := evalInstrs_det_prefix hpreF ha2
          obtain ⟨fa4, stD, _, hcD, ha4⟩ := evalInstrs_call_cons_elim ha3
          obtain ⟨_, rfl⟩ := H.h_env_find fa4 locs4 gls1 mem2 (E.a e) [] .normal stD hcD
          let locs5 := setAt locs4 8 (E.envFind (E.a e))
          have hs8 : ∀ f, evalInstr env (f + 1) (.localSet 8)
              { locals := locs4, globals := gls1, mem := mem2, stack := [E.envFind (E.a e)] } =
              .ok .normal { locals := locs5, globals := gls1, mem := mem2, stack := [] } := fun _ => rfl
          obtain ⟨fa5, _, ha5⟩ := evalInstrs_step hs8 ha4
          rcases parCheckDeclLt_elim (dIdx := 8) (errIdx := 7) rfl ha5 with rfl | ⟨hpos, hlt, fa6, _, hpushC⟩
          · exact Or.inl rfl
          · rcases parPushChild_elim H H.h_expr_c rfl hpushC with rfl | ⟨fa7, memA, _, hltA, hstA, hbr1⟩
            · exact Or.inl rfl
            · obtain ⟨rfl, rfl⟩ := evalInstrs_br_elim hbr1
              right; refine ⟨rfl, ?_⟩
              have hl8 : locs5 8 = E.envFind (E.a e) := by simp [locs5, setAt]
              have hl1 : locs5 1 = maxDecl := by simp [locs5, locs4, setAt, hl1]
              dsimp only at hpos hlt; rw [hl8] at hpos hlt; rw [hl1] at hlt
              have hle1 : spBase.toNat ≤ (sp - 4).toNat := by omega
              have hglA : gls1 Deep.GlobalId.g_sp_b = sp - 4 := by simp [gls1, setAt]
              have heLoc : locs5 4 = e := by simp [locs5, locs4, setAt, hl4]
              dsimp only at hltA hstA; rw [hglA] at hltA hstA; rw [heLoc] at hstA
              have hsp1_4 : ((sp - 4) + 4).toNat = (sp - 4).toNat + 4 := by
                rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                rw [h4, Nat.mod_eq_of_lt (by omega)]
              have hcacheA := cacheInv_of_store_spb (by omega) hstA hcache2
              exact mk_next_inv hinv
                (fun y hy => by
                  rcases hpop2 y hy with hy1 | rfl
                  · left; simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                    exact onStack_push_old hle1 hltA hstA hy1
                  · exact Or.inr rfl)
                (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
                (by simp [gls1, setAt]; omega)
                hl1 (by simp [locs5, locs4, setAt, hl2])
                (by simp [locs5, locs4, setAt]; exact hl9)
                (by simp [locs5, locs4, setAt]; exact hl10)
                rfl hcacheA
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
        have hpreT11 : evalInstrs env 10 [.localGet 6, .i32Const 11, .i32Eq]
            { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
            .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 11)] } := by
          simp [evalInstrs, evalInstr, hl6, tag]
        obtain ⟨f25, _, h25⟩ := evalInstrs_det_prefix hpreT11 helse10
        rcases evalInstrs_ifEmpty_elim h25 with ⟨ht11, f26, _, hthen11⟩ | ⟨hnt11, f26, _, helse11⟩
        · have htag11 : E.tag e = 11 := beq_iff_eq.mp (by cases hb : (tag == 11) <;> simp [hb, boolToU32] at ht11; rfl)
          have hbody11 : ∀ {cb stb},
              evalInstrs env f26 [
                .localGet 4, .call Deep.FuncId.chk_expr_a, .call Deep.FuncId.chk_spb_push, .i32Eqz,
                .ifElse .empty [.br 4] [], .br 1
              ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
              cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
            intro cb stb hb
            rcases parPushChild_elim H H.h_expr_a rfl hb with rfl | ⟨fa1, memA, _, hltA, hstA, hbr1⟩
            · exact Or.inl rfl
            · obtain ⟨rfl, rfl⟩ := evalInstrs_br_elim hbr1
              right; refine ⟨rfl, ?_⟩
              have hle1 : spBase.toNat ≤ (sp - 4).toNat := by omega
              have hglA : gls1 Deep.GlobalId.g_sp_b = sp - 4 := by simp [gls1, setAt]
              have heLoc : locs3 4 = e := by exact hl4
              dsimp only at hltA hstA; rw [hglA] at hltA hstA; rw [heLoc] at hstA
              have hsp1_4 : ((sp - 4) + 4).toNat = (sp - 4).toNat + 4 := by
                rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                rw [h4, Nat.mod_eq_of_lt (by omega)]
              have hcacheA := cacheInv_of_store_spb (by omega) hstA hcache2
              exact mk_next_inv hinv
                (fun y hy => by
                  rcases hpop2 y hy with hy1 | rfl
                  · left; simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                    exact onStack_push_old hle1 hltA hstA hy1
                  · exact Or.inr rfl)
                (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
                (by simp [gls1, setAt]; omega)
                (by exact hl1)
                (by exact hl2)
                (by exact hl9)
                (by exact hl10)
                rfl hcacheA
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
          obtain ⟨rfl, rfl⟩ := evalInstrs_br_elim helse11
          right; left; refine ⟨rfl, fun z => S z ∨ z = e, ?_⟩
          exact mk_next_inv hinv (by simp [gls1, setAt]; exact hpop2)
            (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
            (by simp [gls1, setAt]; omega)
            (by exact hl1)
            (by exact hl2)
            (by exact hl9)
            (by exact hl10)
            rfl hcache2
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


/-- Helper for tags 3–7 (`Const`, `App`, `Lam`/`ForallE`, `LetE`), delegating tags 8–11 to `par_loop_tags_8_11`. -/
private theorem par_loop_tags_3_7 {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {root maxDecl spBase e : UInt32} {S : UInt32 → Prop}
    {locs gls locs3 : Nat → UInt32} {mem mem2 : Mem} {f : Nat} {ctrl : Control} {st' : State}
    (hinv : ParLoopInv E root maxDecl spBase S { locals := locs, globals := gls, mem := mem, stack := [] })
    (hltSp : spBase.toNat < (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp4 : (gls Deep.GlobalId.g_sp_b - 4).toNat = (gls Deep.GlobalId.g_sp_b).toNat - 4)
    (hl1 : locs3 1 = maxDecl) (hl2 : locs3 2 = spBase)
    (hl4 : locs3 4 = e) (hl6 : locs3 6 = E.tag e)
    (hl9 : locs3 9 ≠ 0xFFFFFFFF → locs3 9 = E.envFind E.natName)
    (hl10 : locs3 10 ≠ 0xFFFFFFFF → locs3 10 = E.envFind E.strName)
    (hcache2 : CacheInv E maxDecl (fun z => S z ∨ z = e) mem2)
    (hpop2 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b) mem y →
        OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y ∨ y = e)
    (h10 : evalInstrs env f parLoopTagsAll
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
  rw [← hspEqG] at hspBaseLe hspLim hspAl hltSp hsp4 hpop2 h10
  let gls1 := setAt gls Deep.GlobalId.g_sp_b (sp - 4)
  let tag := E.tag e
  change evalInstrs env f
    ((((((((parLoopTagConst ++ parLoopTagApp) ++ parLoopTagLamForall) ++ parLoopTagLet) ++
      parLoopTagLitNat) ++ parLoopTagLitStr) ++ parLoopTagProj) ++ parLoopTagMData) ++ [.br 0])
    { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok ctrl st' at h10
  have hpreT3 : evalInstrs env 10 [.localGet 6, .i32Const 3, .i32Eq]
      { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
      .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 3)] } := by
    simp [evalInstrs, evalInstr, hl6, tag]
  obtain ⟨f11, _, h11⟩ := evalInstrs_det_prefix hpreT3 h10
  rcases evalInstrs_ifEmpty_elim h11 with ⟨ht3, f12, _, hthen3⟩ | ⟨hnt3, f12, _, helse3⟩
  · have htag3 : E.tag e = 3 := beq_iff_eq.mp (by cases hb : (tag == 3) <;> simp [hb, boolToU32] at ht3; rfl)
    have hbody3 : ∀ {cb stb},
        evalInstrs env f12 [
          .localGet 4, .call Deep.FuncId.chk_expr_a, .localSet 7,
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
      have hsA : ∀ f, evalInstr env (f + 1) (.localGet 4) { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
          .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [e] } := by
        intro f; simp [evalInstr, hl4]
      obtain ⟨fa1, _, ha1⟩ := evalInstrs_step hsA hb
      obtain ⟨fa2, stA, _, hcA, ha2⟩ := evalInstrs_call_cons_elim ha1
      obtain ⟨_, rfl⟩ := H.h_expr_a fa2 locs3 gls1 mem2 e [] .normal stA hcA
      let locs4 := setAt locs3 7 (E.a e)
      have hpreF : evalInstrs env 10 [.localSet 7, .localGet 7]
          { locals := locs3, globals := gls1, mem := mem2, stack := [E.a e] } =
          .ok .normal { locals := locs4, globals := gls1, mem := mem2, stack := [E.a e] } := by
        simp [evalInstrs, evalInstr, locs4, setAt]
      obtain ⟨fa3, _, ha3⟩ := evalInstrs_det_prefix hpreF ha2
      obtain ⟨fa4, stD, _, hcD, ha4⟩ := evalInstrs_call_cons_elim ha3
      obtain ⟨_, rfl⟩ := H.h_env_find fa4 locs4 gls1 mem2 (E.a e) [] .normal stD hcD
      let locs5 := setAt locs4 8 (E.envFind (E.a e))
      have hs8 : ∀ f, evalInstr env (f + 1) (.localSet 8)
          { locals := locs4, globals := gls1, mem := mem2, stack := [E.envFind (E.a e)] } =
          .ok .normal { locals := locs5, globals := gls1, mem := mem2, stack := [] } := fun _ => rfl
      obtain ⟨fa5, _, ha5⟩ := evalInstrs_step hs8 ha4
      rcases parCheckDeclLt_elim (dIdx := 8) (errIdx := 7) rfl ha5 with rfl | ⟨hpos, hlt, fa6, _, hbr1⟩
      · exact Or.inl rfl
      · obtain ⟨rfl, rfl⟩ := evalInstrs_br_elim hbr1
        have hl8 : locs5 8 = E.envFind (E.a e) := by simp [locs5, setAt]
        have hl1 : locs5 1 = maxDecl := by simp [locs5, locs4, setAt, hl1]
        dsimp only at hpos hlt; rw [hl8] at hpos hlt; rw [hl1] at hlt
        exact Or.inr ⟨rfl, hpos, hlt, rfl, rfl, rfl, hl1,
          by simp [locs5, locs4, setAt, hl2],
          by simp [locs5, locs4, setAt]; exact hl9,
          by simp [locs5, locs4, setAt]; exact hl10⟩
    rcases hthen3 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
    · rcases hbody3 hb with hc | ⟨hc, _⟩ <;> cases hc
    · rcases hbody3 hb with hc | ⟨hc, _⟩ <;> cases hc
    · rcases hbody3 hb with hc | ⟨hc, _⟩ <;> cases hc
    · rcases hbody3 hb with hc | ⟨hc, hpos, hlt, hgl, hm, hs, hl1, hl2, hl9, hl10⟩
      · cases hc; exact Or.inr (Or.inr rfl)
      · cases hc
        right; left; refine ⟨rfl, fun z => S z ∨ z = e, ?_⟩
        exact mk_next_inv hinv (by rw [hgl, hm]; exact hpop2)
          (by rw [hgl]; simp [gls1, setAt]; omega) (by rw [hgl]; simp [gls1, setAt]; omega)
          (by rw [hgl]; simp [gls1, setAt]; omega) hl1 hl2 hl9 hl10 hs (hm ▸ hcache2)
          ⟨fun _ => ⟨hpos, hlt⟩, (fun ht => by rw [htag3] at ht; cases ht), (fun ht => by rw [htag3] at ht; cases ht), (fun ht => by rw [htag3] at ht; cases ht)⟩
          (fun y hxy => by unfold ExprChild at hxy; simp [htag3] at hxy)
  · -- Not tag 3 -> Tag 4: App
    have hnt3' : E.tag e ≠ 3 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 3) <;> simp [hb, boolToU32] at hnt3; rfl)
    have hpreT4 : evalInstrs env 10 [.localGet 6, .i32Const 4, .i32Eq]
        { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
        .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 4)] } := by
      simp [evalInstrs, evalInstr, hl6, tag]
    obtain ⟨f13, _, h13⟩ := evalInstrs_det_prefix hpreT4 helse3
    rcases evalInstrs_ifEmpty_elim h13 with ⟨ht4, f14, _, hthen4⟩ | ⟨hnt4, f14, _, helse4⟩
    · have htag4 : E.tag e = 4 := beq_iff_eq.mp (by cases hb : (tag == 4) <;> simp [hb, boolToU32] at ht4; rfl)
      have hbody4 : ∀ {cb stb},
          evalInstrs env f14 [
            .localGet 4, .call Deep.FuncId.chk_expr_b, .call Deep.FuncId.chk_spb_push, .i32Eqz,
            .ifElse .empty [.br 4] [],
            .localGet 4, .call Deep.FuncId.chk_expr_a, .call Deep.FuncId.chk_spb_push, .i32Eqz,
            .ifElse .empty [.br 4] [], .br 1
          ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
          cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
        intro cb stb hb
        rcases parPushChild_elim H H.h_expr_b rfl hb with rfl | ⟨fa1, memA, _, hltA, hstA, ha1⟩
        · exact Or.inl rfl
        · rcases parPushChild_elim H H.h_expr_a rfl ha1 with rfl | ⟨fa2, memB, _, hltB, hstB, hbr1⟩
          · exact Or.inl rfl
          · obtain ⟨rfl, rfl⟩ := evalInstrs_br_elim hbr1
            right; refine ⟨rfl, ?_⟩
            have hle1 : spBase.toNat ≤ (sp - 4).toNat := by omega
            have hsp1_4 : ((sp - 4) + 4).toNat = (sp - 4).toNat + 4 := by
              rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
              rw [h4, Nat.mod_eq_of_lt (by omega)]
            have hsp2_4 : (((sp - 4) + 4) + 4).toNat = ((sp - 4) + 4).toNat + 4 := by
              rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
              simp [gls1, setAt] at hltB; rw [h4, Nat.mod_eq_of_lt (by omega)]
            have hglA : gls1 Deep.GlobalId.g_sp_b = sp - 4 := by simp [gls1, setAt]
            have heLoc : locs3 4 = e := by exact hl4
            dsimp only at hltA hstA; rw [hglA] at hltA hstA; rw [heLoc] at hstA
            simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte, heLoc] at hltB hstB
            have hcacheA : CacheInv E maxDecl (fun z => S z ∨ z = e) memA :=
              cacheInv_of_store_spb (by omega) hstA hcache2
            have hcacheB : CacheInv E maxDecl (fun z => S z ∨ z = e) memB :=
              cacheInv_of_store_spb (by omega) hstB hcacheA
            exact mk_next_inv hinv
              (fun y hy => by
                rcases hpop2 y hy with hy1 | rfl
                · left; simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                  exact onStack_push_old (by omega) hltB hstB (onStack_push_old hle1 hltA hstA hy1)
                · exact Or.inr rfl)
              (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
              (by simp [gls1, setAt]; omega)
              (by exact hl1)
              (by exact hl2)
              (by exact hl9)
              (by exact hl10)
              rfl hcacheB
              ⟨(fun ht => by rw [htag4] at ht; cases ht), (fun ht => by rw [htag4] at ht; cases ht),
               (fun ht => by rw [htag4] at ht; cases ht), (fun ht => by rw [htag4] at ht; cases ht)⟩
              (fun y hxy => by
                simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                rcases hxy with ⟨_, ⟨_, rfl | rfl⟩ | ⟨h56, _⟩ | ⟨h7, _⟩ | ⟨h10, _⟩ | ⟨h11, _⟩⟩
                · exact onStack_push_new (by omega) hltB (by omega) hstB
                · exact onStack_push_old (by omega) hltB hstB (onStack_push_new hle1 hltA (by omega) hstA)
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
    · -- Not tag 4 -> Tag 5 / 6: Lam / ForallE
      have hnt4' : E.tag e ≠ 4 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 4) <;> simp [hb, boolToU32] at hnt4; rfl)
      have hpreT56 : evalInstrs env 15 [.localGet 6, .i32Const 5, .i32Eq, .localGet 6, .i32Const 6, .i32Eq, .i32Or]
          { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
          .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 5) ||| boolToU32 (tag == 6)] } := by
        simp [evalInstrs, evalInstr, hl6, tag]
      obtain ⟨f15, _, h15⟩ := evalInstrs_det_prefix hpreT56 helse4
      rcases evalInstrs_ifEmpty_elim h15 with ⟨ht56, f16, _, hthen56⟩ | ⟨hnt56, f16, _, helse56⟩
      · have htag56 : E.tag e = 5 ∨ E.tag e = 6 := by
          cases h5 : (tag == 5) <;> cases h6 : (tag == 6) <;> simp [h5, h6, boolToU32] at ht56
          · exact Or.inr (beq_iff_eq.mp h6)
          · exact Or.inl (beq_iff_eq.mp h5)
          · exact Or.inl (beq_iff_eq.mp h5)
        have hbody56 : ∀ {cb stb},
            evalInstrs env f16 [
              .localGet 4, .call Deep.FuncId.chk_expr_c, .call Deep.FuncId.chk_spb_push, .i32Eqz,
              .ifElse .empty [.br 4] [],
              .localGet 4, .call Deep.FuncId.chk_expr_b, .call Deep.FuncId.chk_spb_push, .i32Eqz,
              .ifElse .empty [.br 4] [], .br 1
            ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
            cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
          intro cb stb hb
          rcases parPushChild_elim H H.h_expr_c rfl hb with rfl | ⟨fa1, memA, _, hltA, hstA, ha1⟩
          · exact Or.inl rfl
          · rcases parPushChild_elim H H.h_expr_b rfl ha1 with rfl | ⟨fa2, memB, _, hltB, hstB, hbr1⟩
            · exact Or.inl rfl
            · obtain ⟨rfl, rfl⟩ := evalInstrs_br_elim hbr1
              right; refine ⟨rfl, ?_⟩
              have hle1 : spBase.toNat ≤ (sp - 4).toNat := by omega
              have hsp1_4 : ((sp - 4) + 4).toNat = (sp - 4).toNat + 4 := by
                rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                rw [h4, Nat.mod_eq_of_lt (by omega)]
              have hsp2_4 : (((sp - 4) + 4) + 4).toNat = ((sp - 4) + 4).toNat + 4 := by
                rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                simp [gls1, setAt] at hltB; rw [h4, Nat.mod_eq_of_lt (by omega)]
              have hglA : gls1 Deep.GlobalId.g_sp_b = sp - 4 := by simp [gls1, setAt]
              have heLoc : locs3 4 = e := by exact hl4
              dsimp only at hltA hstA; rw [hglA] at hltA hstA; rw [heLoc] at hstA
              simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte, heLoc] at hltB hstB
              have hcacheA := cacheInv_of_store_spb (by omega) hstA hcache2
              have hcacheB := cacheInv_of_store_spb (by omega) hstB hcacheA
              exact mk_next_inv hinv
                (fun y hy => by
                  rcases hpop2 y hy with hy1 | rfl
                  · left; simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                    exact onStack_push_old (by omega) hltB hstB (onStack_push_old hle1 hltA hstA hy1)
                  · exact Or.inr rfl)
                (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
                (by simp [gls1, setAt]; omega)
                (by exact hl1)
                (by exact hl2)
                (by exact hl9)
                (by exact hl10)
                rfl hcacheB
                ⟨(fun ht => by rcases htag56 with h | h <;> rw [h] at ht <;> cases ht),
                 (fun ht => by rcases htag56 with h | h <;> rw [h] at ht <;> cases ht),
                 (fun ht => by rcases htag56 with h | h <;> rw [h] at ht <;> cases ht),
                 (fun ht => by rcases htag56 with h | h <;> rw [h] at ht <;> cases ht)⟩
                (fun y hxy => by
                  simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                  rcases hxy with ⟨_, ⟨h4, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h7, _⟩ | ⟨h10, _⟩ | ⟨h11, _⟩⟩
                  · rcases htag56 with h | h <;> rw [h] at h4 <;> cases h4
                  · exact onStack_push_new (by omega) hltB (by omega) hstB
                  · exact onStack_push_old (by omega) hltB hstB (onStack_push_new hle1 hltA (by omega) hstA)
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
      · -- Not tag 5/6 -> Tag 7: LetE
        have hnt56' : E.tag e ≠ 5 ∧ E.tag e ≠ 6 := by
          cases h5 : (tag == 5) <;> cases h6 : (tag == 6) <;> simp [h5, h6, boolToU32] at hnt56
          exact ⟨beq_eq_false_iff_ne.mp h5, beq_eq_false_iff_ne.mp h6⟩
        have hpreT7 : evalInstrs env 10 [.localGet 6, .i32Const 7, .i32Eq]
            { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
            .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 7)] } := by
          simp [evalInstrs, evalInstr, hl6, tag]
        obtain ⟨f17, _, h17⟩ := evalInstrs_det_prefix hpreT7 helse56
        rcases evalInstrs_ifEmpty_elim h17 with ⟨ht7, f18, _, hthen7⟩ | ⟨hnt7, f18, _, helse7⟩
        · have htag7 : E.tag e = 7 := beq_iff_eq.mp (by cases hb : (tag == 7) <;> simp [hb, boolToU32] at ht7; rfl)
          have hbody7 : ∀ {cb stb},
              evalInstrs env f18 [
                .localGet 4, .call Deep.FuncId.chk_expr_d, .call Deep.FuncId.chk_spb_push, .i32Eqz,
                .ifElse .empty [.br 4] [],
                .localGet 4, .call Deep.FuncId.chk_expr_c, .call Deep.FuncId.chk_spb_push, .i32Eqz,
                .ifElse .empty [.br 4] [],
                .localGet 4, .call Deep.FuncId.chk_expr_b, .call Deep.FuncId.chk_spb_push, .i32Eqz,
                .ifElse .empty [.br 4] [], .br 1
              ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
              cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
            intro cb stb hb
            rcases parPushChild_elim H H.h_expr_d rfl hb with rfl | ⟨fa1, memA, _, hltA, hstA, ha1⟩
            · exact Or.inl rfl
            · rcases parPushChild_elim H H.h_expr_c rfl ha1 with rfl | ⟨fa2, memB, _, hltB, hstB, ha2⟩
              · exact Or.inl rfl
              · rcases parPushChild_elim H H.h_expr_b rfl ha2 with rfl | ⟨fa3, memC, _, hltC, hstC, hbr1⟩
                · exact Or.inl rfl
                · obtain ⟨rfl, rfl⟩ := evalInstrs_br_elim hbr1
                  right; refine ⟨rfl, ?_⟩
                  have hle1 : spBase.toNat ≤ (sp - 4).toNat := by omega
                  have hglA : gls1 Deep.GlobalId.g_sp_b = sp - 4 := by simp [gls1, setAt]
                  have heLoc : locs3 4 = e := by exact hl4
                  dsimp only at hltA hstA; rw [hglA] at hltA hstA; rw [heLoc] at hstA
                  simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte, heLoc] at hltB hstB hltC hstC
                  have hsp1_4 : ((sp - 4) + 4).toNat = (sp - 4).toNat + 4 := by
                    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                    rw [h4, Nat.mod_eq_of_lt (by omega)]
                  have hsp2_4 : (((sp - 4) + 4) + 4).toNat = ((sp - 4) + 4).toNat + 4 := by
                    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                    rw [h4, Nat.mod_eq_of_lt (by omega)]
                  have hsp3_4 : ((((sp - 4) + 4) + 4) + 4).toNat = (((sp - 4) + 4) + 4).toNat + 4 := by
                    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                    rw [h4, Nat.mod_eq_of_lt (by omega)]
                  have hcacheA := cacheInv_of_store_spb (by omega) hstA hcache2
                  have hcacheB := cacheInv_of_store_spb (by omega) hstB hcacheA
                  have hcacheC := cacheInv_of_store_spb (by omega) hstC hcacheB
                  exact mk_next_inv hinv
                    (fun y hy => by
                      rcases hpop2 y hy with hy1 | rfl
                      · left; simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                        exact onStack_push_old (by omega) hltC hstC
                          (onStack_push_old (by omega) hltB hstB (onStack_push_old hle1 hltA hstA hy1))
                      · exact Or.inr rfl)
                    (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
                    (by simp [gls1, setAt]; omega)
                    (by exact hl1)
                    (by exact hl2)
                    (by exact hl9)
                    (by exact hl10)
                    rfl hcacheC
                    ⟨(fun ht => by rw [htag7] at ht; cases ht), (fun ht => by rw [htag7] at ht; cases ht),
                     (fun ht => by rw [htag7] at ht; cases ht), (fun ht => by rw [htag7] at ht; cases ht)⟩
                    (fun y hxy => by
                      simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                      rcases hxy with ⟨_, ⟨h4, _⟩ | ⟨h56, _⟩ | ⟨_, rfl | rfl | rfl⟩ | ⟨h10, _⟩ | ⟨h11, _⟩⟩
                      · rw [htag7] at h4; cases h4
                      · rcases h56 with h | h <;> rw [htag7] at h <;> cases h
                      · exact onStack_push_new (by omega) hltC (by omega) hstC
                      · exact onStack_push_old (by omega) hltC hstC (onStack_push_new (by omega) hltB (by omega) hstB)
                      · exact onStack_push_old (by omega) hltC hstC
                          (onStack_push_old (by omega) hltB hstB (onStack_push_new hle1 hltA (by omega) hstA))
                      · rw [htag7] at h10; cases h10
                      · rw [htag7] at h11; cases h11)
          rcases hthen7 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
          · rcases hbody7 hb with hc | ⟨hc, _⟩ <;> cases hc
          · rcases hbody7 hb with hc | ⟨hc, _⟩ <;> cases hc
          · rcases hbody7 hb with hc | ⟨hc, _⟩ <;> cases hc
          · rcases hbody7 hb with hc | ⟨hc, hinv'⟩
            · cases hc; exact Or.inr (Or.inr rfl)
            · cases hc; exact Or.inr (Or.inl ⟨rfl, _, hinv'⟩)
        · -- Not tag 7 -> Tag 8: LitNat
          have hnt7' : E.tag e ≠ 7 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 7) <;> simp [hb, boolToU32] at hnt7; rfl)
          exact par_loop_tags_8_11 (locs3 := locs3) H hinv hltSp hsp4 hl1 hl2 hl4 hl6 hl9 hl10
            hcache2 hpop2 hnt3' hnt4' hnt56' hnt7' (by simpa [List.append_assoc] using helse7)

/-- Generic trap elimination for out-of-bounds `i32.load` (keeps `rest` completely opaque). -/
private theorem evalInstrs_load32_none_absurd {env : ModuleEnv} {fuel al : Nat} {off addr ea : UInt32} {rest : List Instr}
    {locs gls : Nat → UInt32} {mem : Mem} {stk : List UInt32} {ctrl : Control} {st' : State}
    (heff : effectiveAddr addr off = some ea) (hld : mem.load32 ea = none)
    (h : evalInstrs env fuel (.i32Load al off :: rest)
      { locals := locs, globals := gls, mem := mem, stack := addr :: stk } = .ok ctrl st') : False := by
  cases fuel with | zero => simp [evalInstrs] at h | succ f1 =>
  cases f1 with | zero => simp [evalInstrs, evalInstr] at h | succ f2 =>
  simp only [evalInstrs, evalInstr, heff, hld] at h; cases h

/-- Generic trap elimination for out-of-bounds `i32.store` (keeps `rest` completely opaque). -/
private theorem evalInstrs_store32_none_absurd {env : ModuleEnv} {fuel al : Nat} {off addr val ea : UInt32} {rest : List Instr}
    {locs gls : Nat → UInt32} {mem : Mem} {stk : List UInt32} {ctrl : Control} {st' : State}
    (heff : effectiveAddr addr off = some ea) (hst : mem.store32 ea val = none)
    (h : evalInstrs env fuel (.i32Store al off :: rest)
      { locals := locs, globals := gls, mem := mem, stack := val :: addr :: stk } = .ok ctrl st') : False := by
  cases fuel with | zero => simp [evalInstrs] at h | succ f1 =>
  cases f1 with | zero => simp [evalInstrs, evalInstr] at h | succ f2 =>
  simp only [evalInstrs, evalInstr, heff, hst] at h; cases h

/-- Standalone evaluation of the 5-instruction prefix before the second cache store. -/
private theorem eval_cache_st1_prefix (env : ModuleEnv) (locs gls : Nat → UInt32) (mem mem1 : Mem)
    (e maxDecl caddr : UInt32)
    (hl1 : locs 1 = maxDecl) (hl4 : locs 4 = e) (hl5 : locs 5 = caddr)
    (hst1 : mem.store32 caddr e = some mem1) :
    evalInstrs env 10 [.localGet 5, .localGet 4, .i32Store 2 0, .localGet 5, .localGet 1]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem1, stack := [maxDecl, caddr] } := by
  simp only [evalInstrs, evalInstr, hl1, hl4, hl5, eff_add_zero, hst1]

/-- Standalone evaluation of the 7-instruction cache-write prefix in the cache-miss path. -/
private theorem eval_cache_store_prefix (env : ModuleEnv) (locs gls : Nat → UInt32) (mem mem1 mem2 : Mem)
    (e maxDecl caddr : UInt32)
    (hl1 : locs 1 = maxDecl) (hl4 : locs 4 = e) (hl5 : locs 5 = caddr)
    (heff4 : effectiveAddr caddr 4 = some (caddr + 4))
    (hst1 : mem.store32 caddr e = some mem1)
    (hst2 : mem1.store32 (caddr + 4) maxDecl = some mem2) :
    evalInstrs env 12
      [.localGet 5, .localGet 4, .i32Store 2 0,
       .localGet 5, .localGet 1, .i32Store 2 4, .localGet 4]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem2, stack := [e] } := by
  simp only [evalInstrs, evalInstr, hl1, hl4, hl5, eff_add_zero, heff4, hst1, hst2]

/-- Helper for the cache-miss branch of `par_loop_body_step` (store `(e, maxDecl)` + call `chk_expr_tag` + dispatch). -/
private theorem par_loop_cache_miss {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {root maxDecl spBase e : UInt32} {S : UInt32 → Prop}
    {locs gls locs2 : Nat → UInt32} {mem : Mem} {f7 : Nat} {ctrl : Control} {st' : State}
    (hinv : ParLoopInv E root maxDecl spBase S { locals := locs, globals := gls, mem := mem, stack := [] })
    (hltSp : spBase.toNat < (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp4 : (gls Deep.GlobalId.g_sp_b - 4).toNat = (gls Deep.GlobalId.g_sp_b).toNat - 4)
    (heEq : e = mem.read32 (gls Deep.GlobalId.g_sp_b - 4))
    (hl1 : locs2 1 = maxDecl) (hl2 : locs2 2 = spBase)
    (hl4 : locs2 4 = e) (hl5 : locs2 5 = parCacheAddr e)
    (hl9 : locs2 9 ≠ 0xFFFFFFFF → locs2 9 = E.envFind E.natName)
    (hl10 : locs2 10 ≠ 0xFFFFFFFF → locs2 10 = E.envFind E.strName)
    (hmiss : evalInstrs env (f7 + 1)
      ([.localGet 5, .localGet 4, .i32Store 2 0,
        .localGet 5, .localGet 1, .i32Store 2 4,
        .localGet 4, .call Deep.FuncId.chk_expr_tag, .localSet 6] ++ parLoopTagsAll)
      { locals := locs2, globals := setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b - 4),
        mem := mem, stack := [] } = .ok ctrl st') :
    (ctrl = .br 1 ∧ AllDeclsLt E maxDecl root ∧ CacheValid E st'.mem ∧
      st'.locals 2 = spBase ∧ st'.stack = []) ∨
    (ctrl = .br 0 ∧ ∃ S', ParLoopInv E root maxDecl spBase S' st') ∨
    ctrl = .br 2 := by
  have hspBaseGe := hinv.spBase_ge
  have hspAl := hinv.sp_align; dsimp only at hspAl
  let gls1 := setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b - 4)
  have hcb : (parCacheAddr e).toNat + 8 ≤ 0x38800000 := (parCacheAddr_bounds e).2.1
  have heff4 : effectiveAddr (parCacheAddr e) 4 = some (parCacheAddr e + 4) := by
    rw [← u32_add4_comm]; exact eff_add_four (by omega)
  cases hst1 : mem.store32 (parCacheAddr e) e with
  | none =>
    have hpreA : evalInstrs env 5 [.localGet 5, .localGet 4]
        { locals := locs2, globals := gls1, mem := mem, stack := [] } =
        .ok .normal { locals := locs2, globals := gls1, mem := mem, stack := [e, parCacheAddr e] } := by
      rw [← hl5, ← hl4]; rfl
    obtain ⟨fA, _, hA⟩ := evalInstrs_det_prefix hpreA hmiss
    exact False.elim (evalInstrs_store32_none_absurd (eff_add_zero (parCacheAddr e)) hst1 hA)
  | some mem1 =>
    cases hst2 : mem1.store32 (parCacheAddr e + 4) maxDecl with
    | none =>
      have hpreSt1 := eval_cache_st1_prefix env locs2 gls1 mem mem1 e maxDecl (parCacheAddr e) hl1 hl4 hl5 hst1
      obtain ⟨f7', _, h7'⟩ := evalInstrs_det_prefix hpreSt1 hmiss
      exact False.elim (evalInstrs_store32_none_absurd heff4 hst2 h7')
    | some mem2 =>
      have hpreStore := eval_cache_store_prefix env locs2 gls1 mem mem1 mem2 e maxDecl (parCacheAddr e)
        hl1 hl4 hl5 heff4 hst1 hst2
      obtain ⟨f8, _, h8⟩ := evalInstrs_det_prefix hpreStore hmiss
      obtain ⟨f9, stTag, _, hcTag, h9⟩ := evalInstrs_call_cons_elim h8
      obtain ⟨_, rfl⟩ := H.h_expr_tag f9 locs2 gls1 mem2 e [] .normal stTag hcTag
      let tag := E.tag e
      let locs3 := setAt locs2 6 tag
      have hstepSet6 : ∀ f, evalInstr env (f + 1) (.localSet 6)
          { locals := locs2, globals := gls1, mem := mem2, stack := [tag] } =
          .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [] } := fun _ => rfl
      obtain ⟨f10, _, h10⟩ := evalInstrs_step hstepSet6 h9
      have hcache2 : CacheInv E maxDecl (fun z => S z ∨ z = e) mem2 :=
        cacheInv_write_pair hinv.cache_inv hst1 hst2
      have hpop2 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b) mem y →
          OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y ∨ y = e := by
        intro y hy
        rcases onStack_pop hspBaseGe hltSp hspAl hy with hy1 | hye
        · exact Or.inl (onStack_of_store_cache hspBaseGe hst1 hst2 hy1)
        · exact Or.inr (hye.trans heEq.symm)
      exact par_loop_tags_3_7 (locs3 := locs3) H hinv hltSp hsp4
        (by simp only [locs3, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl1])
        (by simp only [locs3, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl2])
        (by simp only [locs3, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl4])
        (by simp only [locs3, setAt, beq_self_eq_true, ↓reduceIte, tag])
        (by simp only [locs3, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hl9)
        (by simp only [locs3, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hl10)
        hcache2 hpop2 h10

/-- Standalone evaluation of the loop-header stack-empty check (`g_sp_b ≤ spBase`). -/
private theorem eval_loop_hdr_check (env : ModuleEnv) (locs gls : Nat → UInt32) (mem : Mem)
    (spBase : UInt32) (hl2 : locs 2 = spBase) :
    evalInstrs env 10 [.globalGet Deep.GlobalId.g_sp_b, .localGet 2, .i32LeU]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem,
                    stack := [boolToU32 (gls Deep.GlobalId.g_sp_b ≤ spBase)] } := by
  rw [← hl2]; rfl

/-- Standalone evaluation of popping `g_sp_b := sp - 4` when `¬(sp ≤ spBase)`. -/
private theorem eval_loop_pop_sp (env : ModuleEnv) (locs gls : Nat → UInt32) (mem : Mem)
    (spBase : UInt32) (hdone : ¬(gls Deep.GlobalId.g_sp_b ≤ spBase)) :
    evalInstrs env 12
      [.brIf 1, .globalGet Deep.GlobalId.g_sp_b, .i32Const 4, .i32Sub, .globalSet Deep.GlobalId.g_sp_b,
       .globalGet Deep.GlobalId.g_sp_b]
      { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (gls Deep.GlobalId.g_sp_b ≤ spBase)] } =
      .ok .normal { locals := locs, globals := setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b - 4),
                    mem := mem, stack := [gls Deep.GlobalId.g_sp_b - 4] } := by
  simp only [evalInstrs, evalInstr, hdone, decide_false, boolToU32_ne_zero, Bool.false_eq_true,
    ↓reduceIte, setAt, beq_self_eq_true]

/-- Standalone evaluation of loading `e` from `sp - 4` and testing `e == 0`. -/
private theorem eval_loop_load_e (env : ModuleEnv) (locs gls1 : Nat → UInt32) (mem : Mem)
    (addr e : UInt32) (hld : mem.load32 addr = some e) :
    evalInstrs env 10 [.i32Load 2 0, .localSet 4, .localGet 4, .i32Eqz]
      { locals := locs, globals := gls1, mem := mem, stack := [addr] } =
      .ok .normal { locals := setAt locs 4 e, globals := gls1, mem := mem, stack := [boolToU32 (e == 0)] } := by
  simp only [evalInstrs, evalInstr, eff_add_zero, hld, setAt, beq_self_eq_true, ↓reduceIte]

/-- Standalone evaluation of loading cache entry word 0 (`ce`) and comparing `ce == e`. -/
private theorem eval_loop_load_c0 (env : ModuleEnv) (locs2 gls1 : Nat → UInt32) (mem : Mem)
    (caddr ce e : UInt32) (hl4 : locs2 4 = e) (hl5 : locs2 5 = caddr)
    (hldC0 : mem.load32 caddr = some ce) :
    evalInstrs env 12 [.i32Load 2 0, .localGet 4, .i32Eq, .localGet 5]
      { locals := locs2, globals := gls1, mem := mem, stack := [caddr] } =
      .ok .normal { locals := locs2, globals := gls1, mem := mem, stack := [caddr, boolToU32 (ce == e)] } := by
  simp only [evalInstrs, evalInstr, eff_add_zero, hldC0, hl4, hl5]

/-- Standalone evaluation of loading cache entry word 1 (`cm`) and computing `hitCond`. -/
private theorem eval_loop_load_c4 (env : ModuleEnv) (locs2 gls1 : Nat → UInt32) (mem : Mem)
    (caddr ce e cm maxDecl : UInt32) (hl1 : locs2 1 = maxDecl)
    (heff4 : effectiveAddr caddr 4 = some (caddr + 4))
    (hldC4 : mem.load32 (caddr + 4) = some cm) :
    evalInstrs env 12 [.i32Load 2 4, .localGet 1, .i32LeU, .i32And]
      { locals := locs2, globals := gls1, mem := mem, stack := [caddr, boolToU32 (ce == e)] } =
      .ok .normal { locals := locs2, globals := gls1, mem := mem,
                    stack := [boolToU32 (ce == e) &&& boolToU32 (cm ≤ maxDecl)] } := by
  simp only [evalInstrs, evalInstr, heff4, hldC4, hl1]

/-- Standalone evaluation of the 12-instruction cache-address calculation prefix (fast kernel check). -/
private theorem eval_caddr_prefix (env : ModuleEnv) (locs1 gls1 : Nat → UInt32) (mem : Mem) (e : UInt32)
    (hl4 : locs1 4 = e) (he0 : e ≠ 0) :
    evalInstrs env 15
      [.brIf 0, .i32Const 0x38400000,
       .localGet 4, .i32Const 0x9E3779B1, .i32Mul, .i32Const 0x7FFFF, .i32And,
       .i32Const 3, .i32Shl, .i32Add, .localSet 5, .localGet 5]
      { locals := locs1, globals := gls1, mem := mem, stack := [boolToU32 (e == 0)] } =
      .ok .normal { locals := setAt locs1 5 (parCacheAddr e), globals := gls1, mem := mem, stack := [parCacheAddr e] } := by
  have he0F : (e == 0) = false := beq_eq_false_iff_ne.mpr he0
  simp only [evalInstrs, evalInstr, he0F, boolToU32_ne_zero, Bool.false_eq_true, ↓reduceIte,
    hl4, setAt, beq_self_eq_true, parCacheAddr]

/-- Single-iteration soundness of `parExprDeclsLtLoopBody`:
    From any state satisfying `ParLoopInv E root maxDecl spBase S st`:
    - If the body exits with `.br 1` (`$done`), then `AllDeclsLt E maxDecl root ∧ CacheValid E st'.mem`!
    - If the body continues with `.br 0` (`$lp`), then `∃ S', ParLoopInv E root maxDecl spBase S' st'`!
    - The only other possible exit is `.br 2` (`$fail`)! (Never `.normal`, `.ret`, or any other `.br`.) -/
private theorem par_loop_body_step {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {root maxDecl spBase : UInt32} {S : UInt32 → Prop} {fuel : Nat} {st : State}
    {ctrl : Control} {st' : State}
    (hinv : ParLoopInv E root maxDecl spBase S st)
    (hev : evalInstrs env fuel parExprDeclsLtLoopBody st = .ok ctrl st') :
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
  have hbodySplit : evalInstrs env fuel
      ([.globalGet Deep.GlobalId.g_sp_b, .localGet 2, .i32LeU] ++
        (.brIf 1 ::
          [.globalGet Deep.GlobalId.g_sp_b, .i32Const 4, .i32Sub, .globalSet Deep.GlobalId.g_sp_b,
           .globalGet Deep.GlobalId.g_sp_b, .i32Load 2 0, .localSet 4,
           .localGet 4, .i32Eqz, .brIf 0,
           .i32Const 0x38400000,
           .localGet 4, .i32Const 0x9E3779B1, .i32Mul, .i32Const 0x7FFFF, .i32And,
           .i32Const 3, .i32Shl, .i32Add, .localSet 5,
           .localGet 5, .i32Load 2 0, .localGet 4, .i32Eq,
           .localGet 5, .i32Load 2 4, .localGet 1, .i32LeU, .i32And,
           .ifElse .empty [.br 1] [],
           .localGet 5, .localGet 4, .i32Store 2 0,
           .localGet 5, .localGet 1, .i32Store 2 4,
           .localGet 4, .call Deep.FuncId.chk_expr_tag, .localSet 6] ++
          parLoopTagsAll))
      { locals := locs, globals := gls, mem := mem, stack := [] } = .ok ctrl st' := hev
  obtain ⟨f1, _, h1⟩ := evalInstrs_det_prefix hpre0 hbodySplit
  by_cases hdone : sp ≤ spBase
  · -- Exits via `br_if 1` -> `.br 1` (`$done`)!
    have hdetDone : evalInstrs env 5 [.brIf 1]
        { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (gls Deep.GlobalId.g_sp_b ≤ spBase)] } =
        .ok (.br 1) { locals := locs, globals := gls, mem := mem, stack := [] } := by
      have ht : decide (gls Deep.GlobalId.g_sp_b ≤ spBase) = true := decide_eq_true hdone
      rw [ht]; rfl
    rcases evalInstrs_append_elim (xs := [.brIf 1]) h1 with ⟨_, hbr⟩ | ⟨_, _, _, hbr, _⟩
    · obtain ⟨rfl, rfl⟩ := evalInstrs_det hbr hdetDone
      obtain ⟨hall, hcv⟩ := parLoopInv_done hinv hdone
      exact Or.inl ⟨rfl, hall, hcv, hlocSp, rfl⟩
    · obtain ⟨hc, _⟩ := evalInstrs_det hbr hdetDone; cases hc
  · -- `spBase < sp`: pop `e = mem.read32 (sp - 4)`
    have hltSp : spBase.toNat < sp.toNat := by
      have hnotle : ¬(sp.toNat ≤ spBase.toNat) := fun h => hdone (UInt32.le_iff_toNat_le.mpr h)
      omega
    have hsp4 : (sp - 4).toNat = sp.toNat - 4 := by
      have h4 : (4 : UInt32).toNat = 4 := rfl
      rw [UInt32.toNat_sub_of_le sp 4 (UInt32.le_iff_toNat_le.mpr (by omega)), h4]
    -- Step past `br_if 1` (not taken) + pop `g_sp_b := sp - 4` + load `e`
    let gls1 := setAt gls Deep.GlobalId.g_sp_b (sp - 4)
    have hprePop := eval_loop_pop_sp env locs gls mem spBase hdone
    obtain ⟨f2, _, h2⟩ := evalInstrs_det_prefix hprePop h1
    cases hldE : mem.load32 (sp - 4) with
    | none =>
      exact False.elim (evalInstrs_load32_none_absurd (eff_add_zero (sp - 4)) hldE h2)
    | some e =>
      have heEq : e = mem.read32 (sp - 4) := by
        unfold Mem.load32 at hldE; split at hldE <;> cases hldE; rfl
      let locs1 := setAt locs 4 e
      have hpreE := eval_loop_load_e env locs gls1 mem (sp - 4) e hldE
      obtain ⟨f3, _, h3⟩ := evalInstrs_det_prefix hpreE h2
      by_cases he0 : e = 0
      · -- `e = 0`: `br_if 0` fires -> continues loop with same `S`!
        subst he0
        have hdet0 : evalInstrs env 5 [.brIf 0]
            { locals := locs1, globals := gls1, mem := mem, stack := [boolToU32 ((0 : UInt32) == 0)] } =
            .ok (.br 0) { locals := locs1, globals := gls1, mem := mem, stack := [] } := rfl
        rcases evalInstrs_append_elim (xs := [.brIf 0]) h3 with ⟨_, hbr⟩ | ⟨_, _, _, hbr, _⟩
        · obtain ⟨rfl, rfl⟩ := evalInstrs_det hbr hdet0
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
        · obtain ⟨hc, _⟩ := evalInstrs_det hbr hdet0; cases hc
      · -- `e ≠ 0`: compute `caddr = parCacheAddr e` and check cache hit
        let caddr := parCacheAddr e
        let locs2 := setAt locs1 5 caddr
        have hpreCaddr := eval_caddr_prefix env locs1 gls1 mem e (by simp [locs1, setAt]) he0
        obtain ⟨f4, _, h4⟩ := evalInstrs_det_prefix hpreCaddr h3
        cases hldC0 : mem.load32 caddr with
        | none =>
          exact False.elim (evalInstrs_load32_none_absurd (eff_add_zero caddr) hldC0 h4)
        | some ce =>
          have hceEq : ce = mem.read32 caddr := by unfold Mem.load32 at hldC0; split at hldC0 <;> cases hldC0; rfl
          have hcb : caddr.toNat + 8 ≤ 0x38800000 := (parCacheAddr_bounds e).2.1
          have heff4 : effectiveAddr caddr 4 = some (caddr + 4) := by
            rw [← u32_add4_comm]; exact eff_add_four (by omega)
          have hpreC1 := eval_loop_load_c0 env locs2 gls1 mem caddr ce e
            (by simp only [locs2, locs1, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte])
            (by simp only [locs2, setAt, beq_self_eq_true, ↓reduceIte])
            hldC0
          obtain ⟨f5, _, h5⟩ := evalInstrs_det_prefix hpreC1 h4
          cases hldC4 : mem.load32 (caddr + 4) with
          | none =>
            exact False.elim (evalInstrs_load32_none_absurd heff4 hldC4 h5)
          | some cm =>
            have hcmEq : cm = mem.read32 (caddr + 4) := by unfold Mem.load32 at hldC4; split at hldC4 <;> cases hldC4; rfl
            let hitCond := boolToU32 (ce == e) &&& boolToU32 (cm ≤ maxDecl)
            have hpreHit := eval_loop_load_c4 env locs2 gls1 mem caddr ce e cm maxDecl
              (by simp only [locs2, locs1, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hlocMax])
              heff4 hldC4
            obtain ⟨f6, _, h6⟩ := evalInstrs_det_prefix hpreHit h5
            rcases evalInstrs_ifEmpty_elim h6 with ⟨hhit, f7, _, hbrHit⟩ | ⟨_, f7, _, hmiss⟩
            · -- Cache hit! `ce == e` and `cm ≤ maxDecl` -> `br 1` exits `if` as `.br 0` (`$lp`)!
              have hboth : ce = e ∧ cm ≤ maxDecl := by
                cases h1b : (ce == e) <;> cases h2b : decide (cm ≤ maxDecl) <;> simp [h1b, h2b, boolToU32] at hhit
                exact ⟨beq_iff_eq.mp h1b, of_decide_eq_true h2b⟩
              have heCov : S e ∨ AllDeclsLt E maxDecl e := by
                rcases hinv.cache_inv e (hceEq.symm.trans hboth.1) he0 with hall | ⟨_, hSe⟩
                · exact Or.inr (AllDeclsLt.mono (hcmEq ▸ hboth.2) hall)
                · exact Or.inl hSe
              rcases hbrHit with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
              · obtain ⟨hc, _⟩ := evalInstrs_br_elim hb; cases hc
              · obtain ⟨hc, _⟩ := evalInstrs_br_elim hb; cases hc
              · obtain ⟨hc, _⟩ := evalInstrs_br_elim hb; cases hc
              · obtain ⟨hc, rfl⟩ := evalInstrs_br_elim hb; cases hc
                right; left; refine ⟨rfl, S, ?_⟩
                refine {
                  spBase_ge := hspBaseGe
                  spBase_al := hspBaseAl
                  spBase_le := by simp [gls1, setAt]; omega
                  sp_le_lim := by simp [gls1, setAt]; omega
                  sp_align := by simp [gls1, setAt]; omega
                  loc_max := by simp [locs2, locs1, setAt, hlocMax]
                  loc_spBase := by simp [locs2, locs1, setAt, hlocSp]
                  loc_nat_d := by simp [locs2, locs1, setAt]; exact hinv.loc_nat_d
                  loc_str_d := by simp [locs2, locs1, setAt]; exact hinv.loc_str_d
                  stk_empty := rfl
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
              exact par_loop_cache_miss (locs2 := locs2) H hinv hltSp hsp4 heEq
                (by simp only [locs2, locs1, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hlocMax])
                (by simp only [locs2, locs1, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hlocSp])
                (by simp only [locs2, locs1, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte])
                (by simp only [locs2, setAt, beq_self_eq_true, ↓reduceIte, caddr])
                (by simp only [locs2, locs1, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hinv.loc_nat_d)
                (by simp only [locs2, locs1, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hinv.loc_str_d)
                hmiss

/-- Arbitrary-fuel soundness of the `$par_expr_decls_lt` loop by induction on `fuel`. -/
private theorem eval_par_loop_sound {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {root maxDecl spBase : UInt32} :
    ∀ fuel (S : UInt32 → Prop) (st : State) (ctrl : Control) (st' : State),
      ParLoopInv E root maxDecl spBase S st →
      evalInstr env fuel (.loop .empty parExprDeclsLtLoopBody) st = .ok ctrl st' →
      (ctrl = .br 0 ∧ AllDeclsLt E maxDecl root ∧ CacheValid E st'.mem ∧
        st'.locals 2 = spBase ∧ st'.stack = []) ∨
      ctrl = .br 1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [evalInstr] at h
  | succ f ih =>
    intro S st ctrl st' hinv h
    simp only [evalInstr] at h
    cases hb : evalInstrs env f parExprDeclsLtLoopBody st with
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
  **Flagship Theorem (`$par_expr_decls_lt` Parallel Acyclicity Soundness — 569 bytes of real Wasm32 bytecode):**
  Whenever executing the exact decoded 546-byte traversal & `return 1` prefix of
  `rawBody_par_expr_decls_lt` (the ONLY path in `$par_expr_decls_lt` that can return `1`, since
  the remaining 23 bytes are `(memory.fill 0x38400000 0 0x00400000)` + `return 0` on `$fail`)
  returns `.ok .ret st'` with `st'.stack = [1]` starting from a sound monotonic DAG cache
  `CacheValid E mem` and valid Work Stack B pointer `0x3B000000 ≤ spBase ≤ 0x3BFFFFF0`:

  1. **Strict Acyclicity / Non-Forward-Reference (`AllDeclsLt E maxDecl root`)**:
     Every `Const` (tag 3), `Proj` (tag 10), `LitNat` (tag 8), and `LitStr` (tag 9) reachable
     from `root` resolves to a declaration ID strictly in `(0, maxDecl)`!
  2. **Monotonic Cache Soundness Preservation (`CacheValid E st'.mem`)**:
     All entries in the 4 MiB monotonic DAG cache `[0x38400000..0x387FFFF8]` remain sound
     for subsequent declarations!
  3. **Work Stack Restoration**: `$g_sp_b` is restored to `spBase`!
-/
theorem par_expr_decls_lt_sound {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {fuel : Nat} {root maxDecl : UInt32} {gls : Nat → UInt32} {mem : Mem} {st' : State}
    (hsp_ge : 0x3B000000 ≤ (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp_le : (gls Deep.GlobalId.g_sp_b).toNat ≤ 0x3BFFFFF0)
    (hsp_al : (gls Deep.GlobalId.g_sp_b).toNat % 4 = 0)
    (hcache : CacheValid E mem)
    (hev : evalInstrs env fuel parExprDeclsLtPrefixInstrs
      { locals := initLocals [root, maxDecl], globals := gls, mem := mem, stack := [] } = .ok .ret st')
    (hret1 : st'.stack = [1]) :
    AllDeclsLt E maxDecl root ∧ CacheValid E st'.mem ∧
    st'.globals Deep.GlobalId.g_sp_b = gls Deep.GlobalId.g_sp_b := by
  by_cases hr0 : root = 0
  · subst hr0
    have hdet : evalInstrs env 12 parExprDeclsLtPrefixInstrs
        { locals := initLocals [0, maxDecl], globals := gls, mem := mem, stack := [] } =
        .ok .ret { locals := initLocals [0, maxDecl], globals := gls, mem := mem, stack := [1] } := by
      unfold parExprDeclsLtPrefixInstrs
      simp only [evalInstrs, evalInstr, initLocals, List.getD, List.getElem?_cons_zero,
        Option.getD_some, beq_self_eq_true, boolToU32_ne_zero, ↓reduceIte]
    obtain ⟨_, rfl⟩ := evalInstrs_det hev hdet
    exact ⟨AllDeclsLt.zero E maxDecl, hcache, rfl⟩
  · have hr0F : (root == 0) = false := beq_eq_false_iff_ne.mpr hr0
    let spBase := gls Deep.GlobalId.g_sp_b
    have hspBaseDef : spBase = gls Deep.GlobalId.g_sp_b := rfl
    rw [← hspBaseDef] at hsp_ge hsp_le hsp_al
    let locs0 := setAt (setAt (setAt (setAt (initLocals [root, maxDecl]) 2 spBase)
      3 (gls Deep.GlobalId.g_par_decl_epoch)) 9 0xFFFFFFFF) 10 0xFFFFFFFF
    have hpre : evalInstrs env 25 [
        .localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
        .globalGet Deep.GlobalId.g_sp_b, .localSet 2,
        .globalGet Deep.GlobalId.g_par_decl_epoch, .localSet 3,
        .i32Const 0xFFFFFFFF, .localSet 9,
        .i32Const 0xFFFFFFFF, .localSet 10,
        .localGet 0]
        { locals := initLocals [root, maxDecl], globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := locs0, globals := gls, mem := mem, stack := [root] } := by
      simp [evalInstrs, evalInstr, initLocals, List.getD, hr0F, boolToU32_ne_zero, locs0, setAt, spBase]
    obtain ⟨f1, _, h1⟩ := evalInstrs_det_prefix hpre hev
    obtain ⟨f2, stP, _, hcP, h2⟩ := evalInstrs_call_cons_elim h1
    obtain ⟨_, hlocP, rP, hstkP, hpush⟩ := eval_chk_spb_push_sound H hcP
    have hsEqz : ∀ f, evalInstr env (f + 1) .i32Eqz stP =
        .ok .normal { stP with stack := [boolToU32 (rP == 0)] } := by
      intro f; simp [evalInstr, hstkP]
    obtain ⟨f3, _, h3⟩ := evalInstrs_step hsEqz h2
    rcases evalInstrs_ifEmpty_elim h3 with ⟨hrP0, f4, _, hret0⟩ | ⟨hrPne, f4, _, hblk⟩
    · rcases hret0 with ⟨_, h0 | h0, _⟩ | ⟨_, h0⟩ | ⟨_, hc, _⟩
      · obtain ⟨hc, _⟩ := evalInstrs_const_ret_elim' h0; cases hc
      · obtain ⟨hc, _⟩ := evalInstrs_const_ret_elim' h0; cases hc
      · obtain ⟨_, hstEq⟩ := evalInstrs_const_ret_elim' h0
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
        cache_inv := cacheInv_of_store_spb hsp_ge hst0 hcache.toCacheInv
        root_cov := Or.inr (Or.inl (by
          rw [hglP]; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          exact onStack_push_new (Nat.le_refl _) hlt0 (by omega) hst0))
        s_node := fun _ h => False.elim h
        s_closed := fun _ _ h => False.elim h
      }
      -- Unwrap outer `block $fail` and inner `block $done` and `loop $lp`
      cases f4 with | zero => simp [evalInstrs, evalInstr] at hblk | succ f5 =>
      cases f5 with | zero => simp [evalInstrs, evalInstr] at hblk | succ f6 =>
      cases f6 with | zero => simp [evalInstrs, evalInstr] at hblk | succ f7 =>
      cases f7 with | zero => simp [evalInstrs, evalInstr] at hblk | succ f8 =>
      simp only [evalInstrs, evalInstr] at hblk
      cases hlp : evalInstr env f8 (.loop .empty parExprDeclsLtLoopBody) { stP with stack := [] } with
      | trap _ => simp [hlp] at hblk
      | ok cl stl =>
        simp only [hlp] at hblk
        rcases eval_par_loop_sound H f8 (fun _ => False) { stP with stack := [] } cl stl hinv0 hlp with
          ⟨rfl, hall, hcv, hloc2, hstkL⟩ | rfl
        · -- `cl = .br 0` -> exits `block $done` normally, sets `g_sp_b := spBase`, returns `[1]`!
          cases f8 with | zero => simp [evalInstr] at hblk | succ f9 =>
          cases f9 with | zero => simp [evalInstrs, evalInstr] at hblk | succ f10 =>
          cases f10 with | zero => simp [evalInstrs, evalInstr] at hblk | succ f11 =>
          simp only [evalInstrs, evalInstr, hloc2, hstkL] at hblk
          cases hblk
          exact ⟨hall, hcv, by simp [setAt, spBase]⟩
        · -- `cl = .br 1` -> exits `block $done` as `.br 0` and `block $fail` as `.normal`, NOT `.ret`!
          cases f8 with | zero => simp at hblk | succ _ => simp at hblk

/-- Unconditional O(1) fast-path of `$par_expr_decls_lt` on `root = 0`:
    returns `[1]` with zero memory reads/writes and zero global mutations. -/
theorem par_expr_decls_lt_zero_root (env : ModuleEnv) (maxDecl : UInt32) (gls : Nat → UInt32) (mem : Mem) :
    execRaw env 20 (parPrefixBytes ++ [0x0b]) [0, maxDecl] gls mem = some ([1], gls, mem) := by
  unfold execRaw; rw [decode_par_expr_decls_lt_prefix]
  simp only [parExprDeclsLtPrefixInstrs, evalInstrs, evalInstr, initLocals, List.getD,
    List.getElem?_cons_zero, Option.getD_some, beq_self_eq_true, boolToU32_ne_zero, ↓reduceIte]

end Proofs.ParAcyclicity

