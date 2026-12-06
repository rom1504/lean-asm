import Kernel
import Generated.ExprSubstBytes
import Proofs.ExprCore

/-!
  `Proofs.SubstSound` — **End-to-End Kernel Soundness Obligation E2:
  Substitution & Abstraction Semantic Refinement on Real Compiled Wasm32 Bytecode**.

  Contribution toward the Top-Level Kernel Soundness Law:
  > Every successful reduction and type-checking operation in `build/lean_kernel_wasi.wasm`
  > preserves the semantics of an independent Lean4Lean-style formal specification of
  > Lean's type theory.

  Discharged Obligations in this module (mechanically tied to `build/lean_kernel_wasi.wasm`
  via `Generated.ExprSubst.wasmSha256 = Generated.wasmSha256`):
  - **E2.1 (100% Byte-Exact Decoding by `rfl`)**:
    Decodes all 7 core substitution & abstraction functions from `build/lean_kernel_wasi.wasm`:
    1. `$expr_lift_bvars` (func idx 80, 223 bytes)
    2. `$expr_instantiate1` (func idx 81, 245 bytes)
    3. `$expr_instantiate_rev` (func idx 82, 323 bytes)
    4. `$expr_abstract1` (func idx 83, 260 bytes)
    5. `$r2_subst_bvar_leaf` (func idx 123, 55 bytes)
    6. `$r2_inst_rev_closed` (func idx 125, 229 bytes)
    7. `$r2_abstract_range` (func idx 129, 101 bytes)
  - **E2.2 (Closed-Term & No-FVar Semantic Refinement — ZERO Memory Writes)**:
    Proves that on any `ExprArena mem` and valid `e`:
    - `lbr(e) ≤ start ∨ delta = 0` → `$expr_lift_bvars(e, start, delta)` returns `[e]`
      with ZERO memory writes, and `A.denote e = (A.denote e).liftBVars start.toNat delta.toNat`.
    - `lbr(e) = 0` → `$expr_instantiate1(e, subst)` returns `[e]` with ZERO memory writes,
      and `A.denote e = Spec.VExpr.instantiate1At (A.denote subst) 0 (A.denote e)`.
    - `n = 0 ∨ lbr(e) = 0` → `$expr_instantiate_rev(e, args_ptr, n)` returns `[e]` with
      ZERO memory writes, matching `Spec.VExpr.instantiateRevClosed`.
    - `lbr(e) ≤ depth` → `$r2_inst_rev_closed(e, args_ptr, n, depth)` returns `[e]` with
      ZERO memory writes, and `A.denote e = Spec.VExpr.instantiateRevClosed args depth.toNat (A.denote e)`.
    - `containsFVar(e) = false` → `$expr_abstract1(e, fvar_id)` returns `[e]` with ZERO
      memory writes, and `A.denote e = (A.denote e).abstract1At fvar_id 0`.
    - `n = 0 ∨ flags(e) = 0` → `$r2_abstract_range(e, fvar_base, n)` returns `[e]` with
      ZERO memory writes.
  - **E2.3 (BVar & FVar Leaf Exactness & Semantic Refinement)**:
    - `$expr_instantiate1` on `BVar(0)` returns `[subst]` directly (zero memory writes),
      and on `BVar(k + 1)` delegates to `$expr_mk_bvar(k)` (exact shift-down by 1).
    - `$expr_instantiate_rev` on `BVar(idx)` (`n ≥ 2`) substitutes `args[n - 1 - idx]`
      when `idx < n` (zero memory writes) and delegates to `$expr_mk_bvar(idx - n)` when `idx ≥ n`.
    - `$r2_subst_bvar_leaf` and `$r2_inst_rev_closed` on `BVar(idx)` preserve `e` when
      `idx < depth`, substitute `args[n - 1 - (idx - depth)]` when `depth ≤ idx < depth + n`
      (zero memory writes), and delegate to `$expr_mk_bvar(idx - n)` when `idx ≥ depth + n`.
    - `$expr_lift_bvars` on `BVar(idx)` with `start ≤ idx` and `delta ≠ 0` delegates to
      `$expr_mk_bvar(idx + delta)`.
    - `$expr_abstract1` on `FVar(fid)` delegates to `$expr_mk_bvar(0)` when `fid = fvar_id`
      and returns `[e]` with zero memory writes when `fid ≠ fvar_id`.

  Remaining Obligations toward End-to-End Kernel Soundness:
  - **E2.4**: Recursive traversal & L2 Subst Cache (`0x38000000`) epoch soundness for
    `$expr_traverse` and `$r2_inst_rev_closed_rec`.
  - **E2.5**: `ExprArena` extension & `lbr`/`has_fvar` preservation for `$expr_mk_bvar`,
    `$expr_mk_app`, `$expr_mk_lam`, `$expr_mk_forall`, `$expr_mk_let`, `$expr_mk_proj`, `$expr_mk_mdata`.
  - **E3–E5**: WHNF (`$whnf`), definitional equality (`$is_def_eq`), type inference (`$infer_type`),
    and declaration acceptance (`$add_decl`) refinement against Lean4Lean's typing judgment.
-/

namespace Proofs.SubstSound

open Wasm Kernel Generated Generated.ExprSubst Proofs.SetError Proofs.ExprCore

-- =============================================================================
-- 1. Exact Decoded ASTs of All 7 Substitution Functions (Proved by `rfl`!)
-- =============================================================================

/-- Exact decoded AST of `$r2_subst_bvar_leaf` (func idx 123, 55 bytes). -/
def r2SubstBvarLeafInstrs : List Instr := [
  .localGet 1, .localGet 4, .i32LtU,
  .ifElse .empty [.localGet 0, .ret] [],
  .localGet 1, .localGet 4, .i32Sub, .localSet 5,
  .localGet 5, .localGet 3, .i32LtU,
  .ifElse .empty [
    .localGet 2, .localGet 3, .i32Const 1, .i32Sub, .localGet 5, .i32Sub,
    .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .ret
  ] [],
  .localGet 1, .localGet 3, .i32Sub,
  .call ExprSubst.FuncId.expr_mk_bvar
]

theorem decode_r2_subst_bvar_leaf :
    Decode.decodeBody rawBody_r2_subst_bvar_leaf = some {
      numLocals := 1, instrs := r2SubstBvarLeafInstrs
    } := by rfl

/-- Exact decoded AST of `$r2_abstract_range` (func idx 129, 101 bytes). -/
def r2AbstractRangeInstrs : List Instr := [
  .localGet 2, .i32Eqz,
  .ifElse .empty [.localGet 0, .ret] [],
  .i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 3,
  .localGet 3, .i32Load 2 28, .i32Eqz,
  .ifElse .empty [.localGet 0, .ret] [],
  .localGet 3, .i32Load 2 0, .i32Const 1, .i32Eq,
  .ifElse .empty [
    .localGet 3, .i32Load 2 4, .localSet 4,
    .localGet 1, .localGet 2, .i32Add, .localSet 5,
    .localGet 4, .localGet 1, .i32GtU, .localGet 4, .localGet 5, .i32LeU, .i32And,
    .ifElse .empty [.localGet 5, .localGet 4, .i32Sub, .call ExprSubst.FuncId.expr_mk_bvar, .ret] [],
    .localGet 0, .ret
  ] [],
  .localGet 0, .localGet 1, .localGet 2, .i32Const 0,
  .call ExprSubst.FuncId.subst_next_epoch,
  .call ExprSubst.FuncId.r2_abstract_range_rec
]

theorem decode_r2_abstract_range :
    Decode.decodeBody rawBody_r2_abstract_range = some {
      numLocals := 3, instrs := r2AbstractRangeInstrs
    } := by rfl

/-- Exact decoded AST of `$expr_lift_bvars` (func idx 80, 223 bytes). -/
def exprLiftBvarsInstrs : List Instr := [
  .localGet 2, .i32Eqz,
  .ifElse .empty [.localGet 0, .ret] [],
  .i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 3,
  .localGet 3, .i32Load 2 24, .localGet 1, .i32LeU,
  .ifElse .empty [.localGet 0, .ret] [],
  .localGet 3, .i32Load 2 0, .localSet 4,
  .localGet 4, .i32Eqz,
  .ifElse .empty [.localGet 3, .i32Load 2 4, .localGet 2, .i32Add, .call ExprSubst.FuncId.expr_mk_bvar, .ret] [],
  .localGet 4, .i32Const 4, .i32Eq,
  .ifElse .empty [
    .localGet 3, .i32Load 2 4, .localSet 5,
    .localGet 3, .i32Load 2 8, .localSet 6,
    .localGet 5, .i32Const 5, .i32Shl, .localSet 7,
    .localGet 6, .i32Const 5, .i32Shl, .localSet 8,
    .localGet 7, .i32Load 2 0x06800018, .localGet 1, .i32LeU, .localGet 7, .i32Load 2 0x06800000, .i32Eqz, .i32Or,
    .localGet 8, .i32Load 2 0x06800018, .localGet 1, .i32LeU, .localGet 8, .i32Load 2 0x06800000, .i32Eqz, .i32Or,
    .i32And,
    .ifElse .empty [
      .localGet 7, .i32Load 2 0x06800018, .localGet 1, .i32GtU,
      .ifElse .empty [.localGet 7, .i32Load 2 0x06800004, .localGet 2, .i32Add, .call ExprSubst.FuncId.expr_mk_bvar, .localSet 5] [],
      .localGet 8, .i32Load 2 0x06800018, .localGet 1, .i32GtU,
      .ifElse .empty [.localGet 8, .i32Load 2 0x06800004, .localGet 2, .i32Add, .call ExprSubst.FuncId.expr_mk_bvar, .localSet 6] [],
      .localGet 5, .localGet 6, .call ExprSubst.FuncId.expr_mk_app, .ret
    ] []
  ] [],
  .localGet 0, .localGet 1, .i32Const 0, .localGet 2, .i32Const 0,
  .call ExprSubst.FuncId.expr_traverse
]

set_option maxRecDepth 2048 in
theorem decode_expr_lift_bvars :
    Decode.decodeBody rawBody_expr_lift_bvars = some {
      numLocals := 6, instrs := exprLiftBvarsInstrs
    } := by rfl

/-- Exact decoded AST of `$expr_instantiate1` (func idx 81, 245 bytes). -/
def exprInstantiate1Instrs : List Instr := [
  .i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 2,
  .localGet 2, .i32Load 2 24, .i32Eqz,
  .ifElse .empty [.localGet 0, .ret] [],
  .localGet 2, .i32Load 2 0, .localSet 3,
  .localGet 3, .i32Eqz,
  .ifElse .empty [
    .localGet 2, .i32Load 2 4, .localSet 8,
    .localGet 8, .i32Eqz,
    .ifElse .empty [.localGet 1, .ret] [],
    .localGet 8, .i32Const 1, .i32Sub, .call ExprSubst.FuncId.expr_mk_bvar, .ret
  ] [],
  .localGet 3, .i32Const 4, .i32Eq,
  .ifElse .empty [
    .localGet 2, .i32Load 2 4, .localSet 4,
    .localGet 2, .i32Load 2 8, .localSet 5,
    .localGet 4, .i32Const 5, .i32Shl, .localSet 6,
    .localGet 5, .i32Const 5, .i32Shl, .localSet 7,
    .localGet 6, .i32Load 2 0x06800018, .i32Eqz, .localGet 6, .i32Load 2 0x06800000, .i32Eqz, .i32Or,
    .localGet 7, .i32Load 2 0x06800018, .i32Eqz, .localGet 7, .i32Load 2 0x06800000, .i32Eqz, .i32Or,
    .i32And,
    .ifElse .empty [
      .localGet 6, .i32Load 2 0x06800018,
      .ifElse .empty [
        .localGet 6, .i32Load 2 0x06800004, .localSet 8,
        .localGet 8, .i32Eqz,
        .ifElse .empty [.localGet 1, .localSet 4]
          [.localGet 8, .i32Const 1, .i32Sub, .call ExprSubst.FuncId.expr_mk_bvar, .localSet 4]
      ] [],
      .localGet 7, .i32Load 2 0x06800018,
      .ifElse .empty [
        .localGet 7, .i32Load 2 0x06800004, .localSet 8,
        .localGet 8, .i32Eqz,
        .ifElse .empty [.localGet 1, .localSet 5]
          [.localGet 8, .i32Const 1, .i32Sub, .call ExprSubst.FuncId.expr_mk_bvar, .localSet 5]
      ] [],
      .localGet 4, .localGet 5, .call ExprSubst.FuncId.expr_mk_app, .ret
    ] []
  ] [],
  .localGet 0, .i32Const 0, .i32Const 1, .localGet 1, .i32Const 0,
  .call ExprSubst.FuncId.expr_traverse
]

set_option maxRecDepth 2048 in
theorem decode_expr_instantiate1 :
    Decode.decodeBody rawBody_expr_instantiate1 = some {
      numLocals := 7, instrs := exprInstantiate1Instrs
    } := by rfl

/-- Exact decoded AST of `$expr_instantiate_rev` (func idx 82, 323 bytes). -/
def exprInstantiateRevInstrs : List Instr := [
  .localGet 2, .i32Eqz,
  .ifElse .empty [.localGet 0, .ret] [],
  .localGet 2, .i32Const 1, .i32Eq,
  .ifElse .empty [.localGet 0, .localGet 1, .i32Load 2 0, .call ExprSubst.FuncId.expr_instantiate1, .ret] [],
  .i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 3,
  .localGet 3, .i32Load 2 24, .i32Eqz,
  .ifElse .empty [.localGet 0, .ret] [],
  .localGet 3, .i32Load 2 0, .localSet 4,
  .localGet 4, .i32Eqz,
  .ifElse .empty [
    .localGet 3, .i32Load 2 4, .localSet 9,
    .localGet 9, .localGet 2, .i32LtU,
    .ifElse .empty [
      .localGet 1, .localGet 2, .i32Const 1, .i32Sub, .localGet 9, .i32Sub,
      .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .ret
    ] [],
    .localGet 9, .localGet 2, .i32Sub, .call ExprSubst.FuncId.expr_mk_bvar, .ret
  ] [],
  .localGet 4, .i32Const 4, .i32Eq,
  .ifElse .empty [
    .localGet 3, .i32Load 2 4, .localSet 5,
    .localGet 3, .i32Load 2 8, .localSet 6,
    .localGet 5, .i32Const 5, .i32Shl, .localSet 7,
    .localGet 6, .i32Const 5, .i32Shl, .localSet 8,
    .localGet 7, .i32Load 2 0x06800018, .i32Eqz, .localGet 7, .i32Load 2 0x06800000, .i32Eqz, .i32Or,
    .localGet 8, .i32Load 2 0x06800018, .i32Eqz, .localGet 8, .i32Load 2 0x06800000, .i32Eqz, .i32Or,
    .i32And,
    .ifElse .empty [
      .localGet 7, .i32Load 2 0x06800018,
      .ifElse .empty [
        .localGet 7, .i32Load 2 0x06800004, .localSet 9,
        .localGet 9, .localGet 2, .i32LtU,
        .ifElse .empty [
          .localGet 1, .localGet 2, .i32Const 1, .i32Sub, .localGet 9, .i32Sub,
          .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 5
        ] [.localGet 9, .localGet 2, .i32Sub, .call ExprSubst.FuncId.expr_mk_bvar, .localSet 5]
      ] [],
      .localGet 8, .i32Load 2 0x06800018,
      .ifElse .empty [
        .localGet 8, .i32Load 2 0x06800004, .localSet 9,
        .localGet 9, .localGet 2, .i32LtU,
        .ifElse .empty [
          .localGet 1, .localGet 2, .i32Const 1, .i32Sub, .localGet 9, .i32Sub,
          .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 6
        ] [.localGet 9, .localGet 2, .i32Sub, .call ExprSubst.FuncId.expr_mk_bvar, .localSet 6]
      ] [],
      .localGet 5, .localGet 6, .call ExprSubst.FuncId.expr_mk_app, .ret
    ] []
  ] [],
  .localGet 0, .i32Const 0, .i32Const 2, .localGet 1, .localGet 2,
  .call ExprSubst.FuncId.expr_traverse
]

set_option maxRecDepth 2048 in
theorem decode_expr_instantiate_rev :
    Decode.decodeBody rawBody_expr_instantiate_rev = some {
      numLocals := 7, instrs := exprInstantiateRevInstrs
    } := by rfl

/-- Exact decoded AST of `$expr_abstract1` (func idx 83, 260 bytes). -/
def exprAbstract1Instrs : List Instr := [
  .i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 2,
  .localGet 2, .i32Load 2 28, .i32Const 1, .i32And, .i32Eqz,
  .ifElse .empty [.localGet 0, .ret] [],
  .localGet 2, .i32Load 2 0, .localSet 3,
  .localGet 3, .i32Const 1, .i32Eq,
  .ifElse .empty [
    .localGet 2, .i32Load 2 4, .localGet 1, .i32Eq,
    .ifElse .empty [.i32Const 0, .call ExprSubst.FuncId.expr_mk_bvar, .ret] [],
    .localGet 0, .ret
  ] [],
  .localGet 3, .i32Const 4, .i32Eq,
  .ifElse .empty [
    .localGet 2, .i32Load 2 4, .localSet 4,
    .localGet 2, .i32Load 2 8, .localSet 5,
    .localGet 4, .i32Const 5, .i32Shl, .localSet 6,
    .localGet 5, .i32Const 5, .i32Shl, .localSet 7,
    .localGet 6, .i32Load 2 0x0680001C, .i32Const 1, .i32And, .i32Eqz,
    .localGet 6, .i32Load 2 0x06800000, .i32Const 1, .i32Eq, .i32Or,
    .localGet 7, .i32Load 2 0x0680001C, .i32Const 1, .i32And, .i32Eqz,
    .localGet 7, .i32Load 2 0x06800000, .i32Const 1, .i32Eq, .i32Or,
    .i32And,
    .ifElse .empty [
      .localGet 6, .i32Load 2 0x06800000, .i32Const 1, .i32Eq,
      .localGet 6, .i32Load 2 0x06800004, .localGet 1, .i32Eq, .i32And,
      .ifElse .empty [.i32Const 0, .call ExprSubst.FuncId.expr_mk_bvar, .localSet 4] [],
      .localGet 7, .i32Load 2 0x06800000, .i32Const 1, .i32Eq,
      .localGet 7, .i32Load 2 0x06800004, .localGet 1, .i32Eq, .i32And,
      .ifElse .empty [.i32Const 0, .call ExprSubst.FuncId.expr_mk_bvar, .localSet 5] [],
      .localGet 4, .localGet 2, .i32Load 2 4, .i32Eq,
      .localGet 5, .localGet 2, .i32Load 2 8, .i32Eq, .i32And,
      .ifElse .empty [.localGet 0, .ret] [],
      .localGet 4, .localGet 5, .call ExprSubst.FuncId.expr_mk_app, .ret
    ] []
  ] [],
  .localGet 0, .i32Const 0, .i32Const 3, .localGet 1, .i32Const 0,
  .call ExprSubst.FuncId.expr_traverse
]

set_option maxRecDepth 2048 in
theorem decode_expr_abstract1 :
    Decode.decodeBody rawBody_expr_abstract1 = some {
      numLocals := 6, instrs := exprAbstract1Instrs
    } := by rfl

/-- Exact decoded AST of `$r2_inst_rev_closed` (func idx 125, 229 bytes). -/
def r2InstRevClosedInstrs : List Instr := [
  .i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 4,
  .localGet 4, .i32Load 2 24, .localGet 3, .i32LeU,
  .ifElse .empty [.localGet 0, .ret] [],
  .localGet 4, .i32Load 2 0, .localSet 5,
  .localGet 5, .i32Eqz,
  .ifElse .empty [
    .localGet 0, .localGet 4, .i32Load 2 4, .localGet 1, .localGet 2, .localGet 3,
    .call ExprSubst.FuncId.r2_subst_bvar_leaf, .ret
  ] [],
  .localGet 5, .i32Const 4, .i32Eq,
  .ifElse .empty [
    .localGet 4, .i32Load 2 4, .localSet 6,
    .localGet 4, .i32Load 2 8, .localSet 7,
    .localGet 6, .i32Const 5, .i32Shl, .localSet 8,
    .localGet 7, .i32Const 5, .i32Shl, .localSet 9,
    .localGet 8, .i32Load 2 0x06800018, .localGet 3, .i32LeU, .localGet 8, .i32Load 2 0x06800000, .i32Eqz, .i32Or,
    .localGet 9, .i32Load 2 0x06800018, .localGet 3, .i32LeU, .localGet 9, .i32Load 2 0x06800000, .i32Eqz, .i32Or,
    .i32And,
    .ifElse .empty [
      .localGet 8, .i32Load 2 0x06800018, .localGet 3, .i32GtU,
      .ifElse .empty [
        .localGet 6, .localGet 8, .i32Load 2 0x06800004, .localGet 1, .localGet 2, .localGet 3,
        .call ExprSubst.FuncId.r2_subst_bvar_leaf, .localSet 6
      ] [],
      .localGet 9, .i32Load 2 0x06800018, .localGet 3, .i32GtU,
      .ifElse .empty [
        .localGet 7, .localGet 9, .i32Load 2 0x06800004, .localGet 1, .localGet 2, .localGet 3,
        .call ExprSubst.FuncId.r2_subst_bvar_leaf, .localSet 7
      ] [],
      .localGet 6, .localGet 7, .call ExprSubst.FuncId.expr_mk_app, .ret
    ] []
  ] [],
  .localGet 0, .localGet 1, .localGet 2, .localGet 3,
  .call ExprSubst.FuncId.subst_next_epoch,
  .call ExprSubst.FuncId.r2_inst_rev_closed_rec
]

set_option maxRecDepth 2048 in
theorem decode_r2_inst_rev_closed :
    Decode.decodeBody rawBody_r2_inst_rev_closed = some {
      numLocals := 6, instrs := r2InstRevClosedInstrs
    } := by rfl

set_option maxRecDepth 4096 in
/-- Sanity check: `Wasm.Decode.decodeBody` also succeeds on `$r2_inst_rev_closed_rec` (741 bytes). -/
theorem decode_r2_inst_rev_closed_rec_isSome :
    (Decode.decodeBody rawBody_r2_inst_rev_closed_rec).isSome = true := by rfl

-- =============================================================================
-- 2. Helper Lemmas for Wasm32 Arithmetic & `args_ptr` Slice Denotation
-- =============================================================================

/-- An `args_ptr` array of `n` `UInt32` ExprIds in linear memory, denoting a list of `MathExpr`s. -/
structure ArgsSlice (mem : ByteMem) (A : ExprArena mem) (argsPtr n : UInt32) where
  denotes   : List Spec.VExpr
  len_eq    : denotes.length = n.toNat
  inBounds  : argsPtr.toNat + n.toNat * 4 ≤ mem.sizeBytes
  noWrap    : argsPtr.toNat + n.toNat * 4 < 2 ^ 32
  elem_valid : ∀ (i : Nat), i < n.toNat →
    A.valid (mem.read32 (argsPtr + (UInt32.ofNat i <<< 2)))
  elem_denote : ∀ (i : Nat) (hi : i < n.toNat),
    A.denote (mem.read32 (argsPtr + (UInt32.ofNat i <<< 2))) = denotes[i]'(by rw [len_eq]; exact hi)

private theorem u32_expr_addr_step (e : UInt32) :
    (0x06800000 : UInt32) + (e <<< (5 &&& 31 : UInt32)) = exprAddr e := rfl

private theorem eff_zero (x : UInt32) : effectiveAddr x 0 = some x := by
  unfold effectiveAddr
  have hlt : (0 : UInt32).toNat + x.toNat < 2 ^ 32 := by
    have h0 : (0 : UInt32).toNat = 0 := rfl
    have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    omega
  simp only [hlt, ↓reduceIte, UInt32.zero_add]

private theorem boolToU32_true_ne_zero : (boolToU32 true != 0) = true := rfl
private theorem boolToU32_false_ne_zero : (boolToU32 false != 0) = false := rfl

private theorem u32_sub_toNat {a b : UInt32} (hle : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [UInt32.toNat_sub_of_le]
  exact UInt32.le_iff_toNat_le.mpr hle

private theorem args_slot_addr_eq (argsPtr n k : UInt32) (hk : k.toNat < n.toNat)
    (hnoWrap : argsPtr.toNat + n.toNat * 4 < 2 ^ 32) :
    argsPtr + (((n - 1) - k) <<< (2 &&& 31 : UInt32)) =
      argsPtr + (UInt32.ofNat (n.toNat - 1 - k.toNat) <<< 2) := by
  have h1n : (1 : UInt32).toNat = 1 := rfl
  have h1 : (1 : UInt32).toNat ≤ n.toNat := by omega
  have hnm1 : (n - 1).toNat = n.toNat - 1 := u32_sub_toNat h1
  have hk2 : k.toNat ≤ (n - 1).toNat := by omega
  have hsub : ((n - 1) - k).toNat = n.toNat - 1 - k.toNat := by
    rw [u32_sub_toNat hk2, hnm1]
  have hof : UInt32.ofNat (n.toNat - 1 - k.toNat) = (n - 1) - k := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (n.toNat - 1 - k.toNat) % 2 ^ 32 = ((n - 1) - k).toNat
    rw [hsub]
    have hlt : n.toNat - 1 - k.toNat < 2 ^ 32 := by omega
    exact Nat.mod_eq_of_lt hlt
  rw [hof]
  rfl

private theorem args_slot_inBounds (argsPtr n : UInt32) (idx memSize : Nat) (hidx : idx < n.toNat)
    (hinB : argsPtr.toNat + n.toNat * 4 ≤ memSize) (hnoWrap : argsPtr.toNat + n.toNat * 4 < 2 ^ 32) :
    (argsPtr + (UInt32.ofNat idx <<< 2)).toNat + 4 ≤ memSize := by
  have hidxLt : idx < 2 ^ 32 := by omega
  have hof : (UInt32.ofNat idx).toNat = idx := by
    change idx % 2 ^ 32 = idx
    exact Nat.mod_eq_of_lt hidxLt
  have hshl : (UInt32.ofNat idx <<< 2).toNat = idx * 4 := by
    rw [UInt32.toNat_shiftLeft, hof]
    have h2 : (2 : UInt32).toNat % 32 = 2 := by decide
    rw [h2]
    omega
  rw [UInt32.toNat_add, hshl]
  omega

private theorem liftBVars_zero_delta : ∀ (e : Spec.VExpr) (start : Nat), e.liftBVars start 0 = e
  | .bvar i, start => by simp [Spec.VExpr.liftBVars]
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .litNat _ _ _, _ | .litStr _, _ => rfl
  | .app f a, start => by simp [Spec.VExpr.liftBVars, liftBVars_zero_delta f, liftBVars_zero_delta a]
  | .lam _ d b _, start => by simp [Spec.VExpr.liftBVars, liftBVars_zero_delta d, liftBVars_zero_delta b]
  | .forallE _ d b _, start => by simp [Spec.VExpr.liftBVars, liftBVars_zero_delta d, liftBVars_zero_delta b]
  | .letE _ t v b, start => by simp [Spec.VExpr.liftBVars, liftBVars_zero_delta t, liftBVars_zero_delta v, liftBVars_zero_delta b]
  | .proj _ _ i, start => by simp [Spec.VExpr.liftBVars, liftBVars_zero_delta i]
  | .mdata i, start => by simp [Spec.VExpr.liftBVars, liftBVars_zero_delta i]

-- =============================================================================
-- 3. Flagship Closed-Term & No-FVar Semantic Refinement (ZERO Memory Writes!)
-- =============================================================================

/--
  **Flagship Theorem (`expr_lift_bvars_closed_refines`)**:
  If `lbr(e) ≤ start` (in particular, for any closed term `lbr(e) = 0`), real compiled
  Wasm32 `$expr_lift_bvars(e, start, delta)` returns `[e]` unchanged with ZERO memory writes
  and ZERO global mutations, and refines `Spec.VExpr.liftBVars`!
-/
theorem expr_lift_bvars_closed_refines {mem : ByteMem} (A : ExprArena mem) (env : ModuleEnv)
    (e start delta : UInt32) (hv : A.valid e)
    (hlbr : (A.denote e).looseBVarRange ≤ start.toNat)
    (globals : Nat → UInt32) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 40 rawBody_expr_lift_bvars [e, start, delta] globals mem =
      some ([e], globals, mem) ∧
    A.denote e = (A.denote e).liftBVars start.toNat delta.toNat := by
  refine ⟨?_, (Spec.VExpr.liftBVars_of_lbr_le delta.toNat (A.denote e) start.toNat hlbr).symm⟩
  unfold byteExecRaw
  rw [decode_expr_lift_bvars]
  by_cases hd0 : delta = 0
  · subst hd0
    simp only [exprLiftBvarsInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      beq_self_eq_true, boolToU32_true_ne_zero, ↓reduceIte]
  · have hdbeq : (delta == 0) = false := beq_false_of_ne hd0
    have he := A.valid_bound e hv
    have heff24 : effectiveAddr (exprAddr e) 24 = some (exprAddr e + 24) :=
      exprAddr_effectiveAddr e 24 he (by decide)
    have hload24 : mem.load32 (exprAddr e + 24) = some (mem.read32 (exprAddr e + 24)) :=
      mem_load32_of_le mem (exprAddr e + 24) (exprField_inBounds e 24 he (by decide) mem hmem)
    have hle : decide (mem.read32 (exprAddr e + 24) ≤ start) = true := by
      rw [decide_eq_true_iff, UInt32.le_iff_toNat_le, A.lbr_sound e hv]
      exact hlbr
    simp only [exprLiftBvarsInstrs, byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.reduceBEq,
      hdbeq, boolToU32_false_ne_zero, Bool.false_eq_true, ↓reduceIte,
      u32_expr_addr_step, beq_self_eq_true, heff24, hload24, hle, boolToU32_true_ne_zero]

/-- Corollary: for any closed term (`lbr = 0`), `$expr_lift_bvars` is a pure identity with zero writes. -/
theorem expr_lift_bvars_of_closed {mem : ByteMem} (A : ExprArena mem) (env : ModuleEnv)
    (e start delta : UInt32) (hv : A.valid e) (hclosed : (A.denote e).looseBVarRange = 0)
    (globals : Nat → UInt32) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 40 rawBody_expr_lift_bvars [e, start, delta] globals mem =
      some ([e], globals, mem) ∧
    A.denote e = (A.denote e).liftBVars start.toNat delta.toNat :=
  expr_lift_bvars_closed_refines A env e start delta hv (by omega) globals hmem

/--
  **Flagship Theorem (`expr_instantiate1_closed_refines`)**:
  If `lbr(e) = 0`, real compiled Wasm32 `$expr_instantiate1(e, subst)` returns `[e]` unchanged
  with ZERO memory writes and ZERO global mutations, and refines `Spec.VExpr.instantiate1At`!
-/
theorem expr_instantiate1_closed_refines {mem : ByteMem} (A : ExprArena mem) (env : ModuleEnv)
    (e subst : UInt32) (hv : A.valid e) (hclosed : (A.denote e).looseBVarRange = 0)
    (globals : Nat → UInt32) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 40 rawBody_expr_instantiate1 [e, subst] globals mem =
      some ([e], globals, mem) ∧
    A.denote e = Spec.VExpr.instantiate1At (A.denote subst) 0 (A.denote e) := by
  refine ⟨?_, (Spec.VExpr.instantiate1At_of_lbr_le (A.denote subst) (A.denote e) 0 (by omega)).symm⟩
  have he := A.valid_bound e hv
  have heff24 : effectiveAddr (exprAddr e) 24 = some (exprAddr e + 24) :=
    exprAddr_effectiveAddr e 24 he (by decide)
  have hload24 : mem.load32 (exprAddr e + 24) = some (mem.read32 (exprAddr e + 24)) :=
    mem_load32_of_le mem (exprAddr e + 24) (exprField_inBounds e 24 he (by decide) mem hmem)
  have hlbr0 : mem.read32 (exprAddr e + 24) = 0 := (A.lbr_eq_zero_iff e hv).mpr hclosed
  unfold byteExecRaw
  rw [decode_expr_instantiate1]
  simp only [exprInstantiate1Instrs, byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD,
    List.getElem?_cons_zero, Option.getD_some, Nat.reduceBEq, Bool.false_eq_true,
    u32_expr_addr_step, beq_self_eq_true, ↓reduceIte,
    heff24, hload24, hlbr0, boolToU32_true_ne_zero]

/--
  **Flagship Theorem (`expr_instantiate_rev_zero_n`)**:
  When `n = 0`, real compiled Wasm32 `$expr_instantiate_rev(e, args_ptr, 0)` returns `[e]`
  immediately with ZERO memory reads or writes!
-/
theorem expr_instantiate_rev_zero_n (env : ModuleEnv) (e argsPtr : UInt32)
    (globals : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw env 40 rawBody_expr_instantiate_rev [e, argsPtr, 0] globals mem =
      some ([e], globals, mem) := by
  unfold byteExecRaw
  rw [decode_expr_instantiate_rev]
  simp only [exprInstantiateRevInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    beq_self_eq_true, boolToU32_true_ne_zero, ↓reduceIte]

/--
  **Flagship Theorem (`expr_instantiate_rev_closed_refines`)**:
  If `lbr(e) = 0` and `n ≥ 2` (or `n = 0`), real compiled Wasm32 `$expr_instantiate_rev(e, args_ptr, n)`
  returns `[e]` unchanged with ZERO memory writes, refining `Spec.VExpr.instantiateRevClosed`!
  (And for `n = 1`, it delegates directly to `$expr_instantiate1`, which also returns `[e]` with zero writes.)
-/
theorem expr_instantiate_rev_closed_refines {mem : ByteMem} (A : ExprArena mem) (env : ModuleEnv)
    (e argsPtr n : UInt32) (hv : A.valid e) (hclosed : (A.denote e).looseBVarRange = 0)
    (hn : n = 0 ∨ 2 ≤ n.toNat) (args : List Spec.VExpr)
    (globals : Nat → UInt32) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 40 rawBody_expr_instantiate_rev [e, argsPtr, n] globals mem =
      some ([e], globals, mem) ∧
    A.denote e = Spec.VExpr.instantiateRevClosed args 0 (A.denote e) := by
  refine ⟨?_, (Spec.VExpr.instantiateRevClosed_of_lbr_le args (A.denote e) 0 (by omega)).symm⟩
  rcases hn with rfl | hge2
  · exact expr_instantiate_rev_zero_n env e argsPtr globals mem
  · have hn0 : n ≠ 0 := fun h => by subst h; simp at hge2
    have hn1 : n ≠ 1 := fun h => by subst h; simp at hge2
    have hbn0 : (n == 0) = false := beq_false_of_ne hn0
    have hbn1 : (n == 1) = false := beq_false_of_ne hn1
    have he := A.valid_bound e hv
    have heff24 : effectiveAddr (exprAddr e) 24 = some (exprAddr e + 24) :=
      exprAddr_effectiveAddr e 24 he (by decide)
    have hload24 : mem.load32 (exprAddr e + 24) = some (mem.read32 (exprAddr e + 24)) :=
      mem_load32_of_le mem (exprAddr e + 24) (exprField_inBounds e 24 he (by decide) mem hmem)
    have hlbr0 : mem.read32 (exprAddr e + 24) = 0 := (A.lbr_eq_zero_iff e hv).mpr hclosed
    unfold byteExecRaw
    rw [decode_expr_instantiate_rev]
    simp only [exprInstantiateRevInstrs, byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.reduceBEq,
      hbn0, hbn1, boolToU32_false_ne_zero, Bool.false_eq_true, ↓reduceIte,
      u32_expr_addr_step, beq_self_eq_true, heff24, hload24, hlbr0, boolToU32_true_ne_zero]

/--
  **Flagship Theorem (`r2_inst_rev_closed_invariance_refines`)**:
  If `lbr(e) ≤ depth` (in particular, for any closed term `lbr(e) = 0`), real compiled
  Wasm32 `$r2_inst_rev_closed(e, args_ptr, n, depth)` returns `[e]` unchanged with
  ZERO memory writes and ZERO global mutations, refining `Spec.VExpr.instantiateRevClosed`!
-/
theorem r2_inst_rev_closed_invariance_refines {mem : ByteMem} (A : ExprArena mem) (env : ModuleEnv)
    (e argsPtr n depth : UInt32) (hv : A.valid e)
    (hlbr : (A.denote e).looseBVarRange ≤ depth.toNat) (args : List Spec.VExpr)
    (globals : Nat → UInt32) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 40 rawBody_r2_inst_rev_closed [e, argsPtr, n, depth] globals mem =
      some ([e], globals, mem) ∧
    A.denote e = Spec.VExpr.instantiateRevClosed args depth.toNat (A.denote e) := by
  refine ⟨?_, (Spec.VExpr.instantiateRevClosed_of_lbr_le args (A.denote e) depth.toNat hlbr).symm⟩
  have he := A.valid_bound e hv
  have heff24 : effectiveAddr (exprAddr e) 24 = some (exprAddr e + 24) :=
    exprAddr_effectiveAddr e 24 he (by decide)
  have hload24 : mem.load32 (exprAddr e + 24) = some (mem.read32 (exprAddr e + 24)) :=
    mem_load32_of_le mem (exprAddr e + 24) (exprField_inBounds e 24 he (by decide) mem hmem)
  have hle : decide (mem.read32 (exprAddr e + 24) ≤ depth) = true := by
    rw [decide_eq_true_iff, UInt32.le_iff_toNat_le, A.lbr_sound e hv]
    exact hlbr
  unfold byteExecRaw
  rw [decode_r2_inst_rev_closed]
  simp only [r2InstRevClosedInstrs, byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.reduceBEq,
    Bool.false_eq_true, u32_expr_addr_step, beq_self_eq_true, ↓reduceIte,
    heff24, hload24, hle, boolToU32_true_ne_zero]

/--
  **Flagship Theorem (`expr_abstract1_no_fvar_refines`)**:
  If `containsFVar(e) = false`, real compiled Wasm32 `$expr_abstract1(e, fvar_id)` returns `[e]`
  unchanged with ZERO memory writes and ZERO global mutations, refining `Spec.VExpr.abstract1At`!
-/
theorem expr_abstract1_no_fvar_refines {mem : ByteMem} (A : ExprArena mem) (env : ModuleEnv)
    (e fvarId : UInt32) (hv : A.valid e) (hnofv : (A.denote e).containsFVar = false)
    (globals : Nat → UInt32) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 40 rawBody_expr_abstract1 [e, fvarId] globals mem =
      some ([e], globals, mem) ∧
    A.denote e = (A.denote e).abstract1At fvarId 0 := by
  refine ⟨?_, (Spec.VExpr.abstract1At_of_no_fvar fvarId (A.denote e) 0 hnofv).symm⟩
  have he := A.valid_bound e hv
  have heff28 : effectiveAddr (exprAddr e) 28 = some (exprAddr e + 28) :=
    exprAddr_effectiveAddr e 28 he (by decide)
  have hload28 : mem.load32 (exprAddr e + 28) = some (mem.read32 (exprAddr e + 28)) :=
    mem_load32_of_le mem (exprAddr e + 28) (exprField_inBounds e 28 he (by decide) mem hmem)
  have hfv0 : (mem.read32 (exprAddr e + 28) &&& 1) = 0 := (A.hasFVar_eq_zero_iff e hv).mpr hnofv
  unfold byteExecRaw
  rw [decode_expr_abstract1]
  simp only [exprAbstract1Instrs, byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD,
    List.getElem?_cons_zero, Option.getD_some, Nat.reduceBEq, Bool.false_eq_true,
    u32_expr_addr_step, beq_self_eq_true, ↓reduceIte,
    heff28, hload28, hfv0, boolToU32_true_ne_zero]

/--
  **Flagship Theorem (`r2_abstract_range_no_fvar_invariance`)**:
  If `n = 0` or `flags(e) = 0`, real compiled Wasm32 `$r2_abstract_range(e, fvar_base, n)`
  returns `[e]` unchanged with ZERO memory writes and ZERO global mutations!
-/
theorem r2_abstract_range_no_fvar_invariance {mem : ByteMem} (A : ExprArena mem) (env : ModuleEnv)
    (e fvarBase n : UInt32) (hv : A.valid e)
    (hcond : n = 0 ∨ mem.read32 (exprAddr e + 28) = 0)
    (globals : Nat → UInt32) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 40 rawBody_r2_abstract_range [e, fvarBase, n] globals mem =
      some ([e], globals, mem) := by
  unfold byteExecRaw
  rw [decode_r2_abstract_range]
  rcases hcond with rfl | hfl0
  · simp only [r2AbstractRangeInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      beq_self_eq_true, boolToU32_true_ne_zero, ↓reduceIte]
  · by_cases hn0 : n = 0
    · subst hn0
      simp only [r2AbstractRangeInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        beq_self_eq_true, boolToU32_true_ne_zero, ↓reduceIte]
    · have hbn0 : (n == 0) = false := beq_false_of_ne hn0
      have he := A.valid_bound e hv
      have heff28 : effectiveAddr (exprAddr e) 28 = some (exprAddr e + 28) :=
        exprAddr_effectiveAddr e 28 he (by decide)
      have hload28 : mem.load32 (exprAddr e + 28) = some (mem.read32 (exprAddr e + 28)) :=
        mem_load32_of_le mem (exprAddr e + 28) (exprField_inBounds e 28 he (by decide) mem hmem)
      simp only [r2AbstractRangeInstrs, byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.reduceBEq,
        hbn0, boolToU32_false_ne_zero, Bool.false_eq_true, ↓reduceIte,
        u32_expr_addr_step, beq_self_eq_true, heff28, hload28, hfl0, boolToU32_true_ne_zero]

-- =============================================================================
-- 4. Flagship BVar & FVar Leaf Exactness + Semantic Refinement
-- =============================================================================

/--
  **Flagship Theorem (`expr_instantiate1_bvar_zero_refines`)**:
  For `e = BVar(0)`, real compiled Wasm32 `$expr_instantiate1(e, subst)` returns `[subst]`
  directly with ZERO memory writes and ZERO global mutations, and refines
  `Spec.VExpr.instantiate1At (A.denote subst) 0 (.bvar 0) = A.denote subst`!
-/
theorem expr_instantiate1_bvar_zero_refines {mem : ByteMem} (A : ExprArena mem) (env : ModuleEnv)
    (e subst : UInt32) (hv : A.valid e) (hbvar : A.denote e = .bvar 0)
    (globals : Nat → UInt32) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 40 rawBody_expr_instantiate1 [e, subst] globals mem =
      some ([subst], globals, mem) ∧
    A.denote subst = Spec.VExpr.instantiate1At (A.denote subst) 0 (A.denote e) := by
  have href : A.denote subst = Spec.VExpr.instantiate1At (A.denote subst) 0 (A.denote e) := by
    rw [hbvar]
    simp only [Spec.VExpr.instantiate1At, Nat.not_lt_zero, ↓reduceIte, liftBVars_zero_delta]
  refine ⟨?_, href⟩
  have he := A.valid_bound e hv
  have hspec := A.node_spec e hv
  rw [hbvar] at hspec
  obtain ⟨htag0, ha0⟩ := hspec
  have hidx0 : mem.read32 (exprAddr e + 4) = 0 :=
    UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ha0)
  have hlbr1 : mem.read32 (exprAddr e + 24) = 1 := by
    have hl := A.lbr_sound e hv
    rw [hbvar] at hl
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hl)
  have heff0 : effectiveAddr (exprAddr e) 0 = some (exprAddr e) := eff_zero (exprAddr e)
  have heff4 : effectiveAddr (exprAddr e) 4 = some (exprAddr e + 4) :=
    exprAddr_effectiveAddr e 4 he (by decide)
  have heff24 : effectiveAddr (exprAddr e) 24 = some (exprAddr e + 24) :=
    exprAddr_effectiveAddr e 24 he (by decide)
  have hload0 : mem.load32 (exprAddr e) = some (mem.read32 (exprAddr e)) := by
    have h := exprField_inBounds e 0 he (by decide) mem hmem
    simpa using mem_load32_of_le mem (exprAddr e) (by simpa using h)
  have hload4 : mem.load32 (exprAddr e + 4) = some (mem.read32 (exprAddr e + 4)) :=
    mem_load32_of_le mem (exprAddr e + 4) (exprField_inBounds e 4 he (by decide) mem hmem)
  have hload24 : mem.load32 (exprAddr e + 24) = some (mem.read32 (exprAddr e + 24)) :=
    mem_load32_of_le mem (exprAddr e + 24) (exprField_inBounds e 24 he (by decide) mem hmem)
  have h1neq0 : ((1 : UInt32) == 0) = false := by decide
  unfold byteExecRaw
  rw [decode_expr_instantiate1]
  simp only [exprInstantiate1Instrs, byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.reduceBEq,
    u32_expr_addr_step, beq_self_eq_true, ↓reduceIte,
    heff24, hload24, hlbr1, h1neq0, boolToU32_false_ne_zero, Bool.false_eq_true,
    heff0, hload0, htag0, boolToU32_true_ne_zero, heff4, hload4, hidx0]

/--
  **Flagship Theorem (`r2_subst_bvar_leaf_lt_depth_refines`)**:
  For `idx < depth`, real compiled Wasm32 `$r2_subst_bvar_leaf(e, idx, args_ptr, n, depth)`
  returns `[e]` unchanged with ZERO memory writes, matching `Spec.VExpr.instantiateRevClosed`!
-/
theorem r2_subst_bvar_leaf_lt_depth_refines (env : ModuleEnv)
    (e idx argsPtr n depth : UInt32) (hlt : idx.toNat < depth.toNat)
    (globals : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw env 30 rawBody_r2_subst_bvar_leaf [e, idx, argsPtr, n, depth] globals mem =
      some ([e], globals, mem) := by
  have hltb : decide (idx < depth) = true := by
    rw [decide_eq_true_iff, UInt32.lt_iff_toNat_lt]; exact hlt
  unfold byteExecRaw
  rw [decode_r2_subst_bvar_leaf]
  simp only [r2SubstBvarLeafInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    hltb, boolToU32_true_ne_zero, ↓reduceIte]

/--
  **Flagship Theorem (`r2_subst_bvar_leaf_subst_refines`)**:
  For `depth ≤ idx < depth + n`, real compiled Wasm32
  `$r2_subst_bvar_leaf(e, idx, args_ptr, n, depth)` returns `[args[n - 1 - (idx - depth)]]`
  directly from linear memory with ZERO memory writes, and its denotation in `ExprArena`
  is EXACTLY `Spec.VExpr.instantiateRevClosed S.denotes depth.toNat (.bvar idx.toNat)`!
-/
theorem r2_subst_bvar_leaf_subst_refines {mem : ByteMem} (A : ExprArena mem) (env : ModuleEnv)
    (e idx argsPtr n depth : UInt32) (S : ArgsSlice mem A argsPtr n)
    (hge : depth.toNat ≤ idx.toNat) (hlt : idx.toNat - depth.toNat < n.toNat)
    (globals : Nat → UInt32) :
    let slotIdx := n.toNat - 1 - (idx.toNat - depth.toNat)
    let res := mem.read32 (argsPtr + (UInt32.ofNat slotIdx <<< 2))
    byteExecRaw env 40 rawBody_r2_subst_bvar_leaf [e, idx, argsPtr, n, depth] globals mem =
      some ([res], globals, mem) ∧
    A.denote res = Spec.VExpr.instantiateRevClosed S.denotes depth.toNat (.bvar idx.toNat) := by
  intro slotIdx res
  have hnotlt : ¬(idx.toNat < depth.toNat) := by omega
  have hltb : decide (idx < depth) = false := by
    rw [decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt]; exact hnotlt
  have hk_toNat : (idx - depth).toNat = idx.toNat - depth.toNat := u32_sub_toNat hge
  have hklt : decide (idx - depth < n) = true := by
    rw [decide_eq_true_iff, UInt32.lt_iff_toNat_lt, hk_toNat]; exact hlt
  have hslotEq := args_slot_addr_eq argsPtr n (idx - depth) (by rw [hk_toNat]; exact hlt) S.noWrap
  simp only [hk_toNat] at hslotEq
  have hslotLt : slotIdx < n.toNat := by omega
  have hload : mem.load32 (argsPtr + (UInt32.ofNat (n.toNat - 1 - (idx.toNat - depth.toNat)) <<< 2)) = some res :=
    mem_load32_of_le mem _ (args_slot_inBounds argsPtr n slotIdx mem.sizeBytes hslotLt S.inBounds S.noWrap)
  constructor
  · unfold byteExecRaw
    rw [decode_r2_subst_bvar_leaf]
    simp only [r2SubstBvarLeafInstrs, byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.reduceBEq,
      hltb, boolToU32_false_ne_zero, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, hklt, boolToU32_true_ne_zero, hslotEq, eff_zero, hload]
  · have hden := S.elem_denote slotIdx hslotLt
    simp only [Spec.VExpr.instantiateRevClosed, hnotlt, ↓reduceIte, S.len_eq, hlt, ↓reduceDIte]
    exact hden

/--
  **Flagship Theorem (`r2_inst_rev_closed_bvar_subst_refines`)**:
  For `e = BVar(idx)` with `depth ≤ idx < depth + n`, real compiled Wasm32
  `$r2_inst_rev_closed(e, args_ptr, n, depth)` substitutes `args[n - 1 - (idx - depth)]`
  with ZERO memory writes, and its denotation is EXACTLY
  `Spec.VExpr.instantiateRevClosed S.denotes depth.toNat (A.denote e)`!
-/
theorem r2_inst_rev_closed_bvar_subst_refines {mem : ByteMem} (A : ExprArena mem) (env : ModuleEnv)
    (henv : env ExprSubst.FuncId.r2_subst_bvar_leaf =
      some { numParams := 5, numResults := 1, rawBytes := rawBody_r2_subst_bvar_leaf })
    (e argsPtr n depth : UInt32) (S : ArgsSlice mem A argsPtr n)
    (hv : A.valid e) (idx : UInt32) (hbvar : A.denote e = .bvar idx.toNat)
    (hge : depth.toNat ≤ idx.toNat) (hlt : idx.toNat - depth.toNat < n.toNat)
    (globals : Nat → UInt32) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    let slotIdx := n.toNat - 1 - (idx.toNat - depth.toNat)
    let res := mem.read32 (argsPtr + (UInt32.ofNat slotIdx <<< 2))
    byteExecRaw env 80 rawBody_r2_inst_rev_closed [e, argsPtr, n, depth] globals mem =
      some ([res], globals, mem) ∧
    A.denote res = Spec.VExpr.instantiateRevClosed S.denotes depth.toNat (A.denote e) := by
  intro slotIdx res
  have he := A.valid_bound e hv
  have hspec := A.node_spec e hv
  rw [hbvar] at hspec
  obtain ⟨htag0, haEq⟩ := hspec
  have ha : mem.read32 (exprAddr e + 4) = idx :=
    UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq haEq)
  have hlbrNat : (mem.read32 (exprAddr e + 24)).toNat = idx.toNat + 1 := by
    have hl := A.lbr_sound e hv; rw [hbvar] at hl; exact hl
  have hle_false : decide (mem.read32 (exprAddr e + 24) ≤ depth) = false := by
    rw [decide_eq_false_iff_not, UInt32.le_iff_toNat_le, hlbrNat]; omega
  have heff0 : effectiveAddr (exprAddr e) 0 = some (exprAddr e) := eff_zero (exprAddr e)
  have heff4 : effectiveAddr (exprAddr e) 4 = some (exprAddr e + 4) :=
    exprAddr_effectiveAddr e 4 he (by decide)
  have heff24 : effectiveAddr (exprAddr e) 24 = some (exprAddr e + 24) :=
    exprAddr_effectiveAddr e 24 he (by decide)
  have hload0 : mem.load32 (exprAddr e) = some (mem.read32 (exprAddr e)) := by
    have h := exprField_inBounds e 0 he (by decide) mem hmem
    simpa using mem_load32_of_le mem (exprAddr e) (by simpa using h)
  have hload4 : mem.load32 (exprAddr e + 4) = some (mem.read32 (exprAddr e + 4)) :=
    mem_load32_of_le mem (exprAddr e + 4) (exprField_inBounds e 4 he (by decide) mem hmem)
  have hload24 : mem.load32 (exprAddr e + 24) = some (mem.read32 (exprAddr e + 24)) :=
    mem_load32_of_le mem (exprAddr e + 24) (exprField_inBounds e 24 he (by decide) mem hmem)
  have hleaf := r2_subst_bvar_leaf_subst_refines A env e idx argsPtr n depth S hge hlt globals
  have hnotlt : ¬(idx.toNat < depth.toNat) := by omega
  have hltb : decide (idx < depth) = false := by
    rw [decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt]; exact hnotlt
  have hk_toNat : (idx - depth).toNat = idx.toNat - depth.toNat := u32_sub_toNat hge
  have hklt : decide (idx - depth < n) = true := by
    rw [decide_eq_true_iff, UInt32.lt_iff_toNat_lt, hk_toNat]; exact hlt
  have hslotEq := args_slot_addr_eq argsPtr n (idx - depth) (by rw [hk_toNat]; exact hlt) S.noWrap
  simp only [hk_toNat] at hslotEq
  have hslotLt : slotIdx < n.toNat := by omega
  have hloadSlot : mem.load32 (argsPtr + (UInt32.ofNat (n.toNat - 1 - (idx.toNat - depth.toNat)) <<< 2)) = some res :=
    mem_load32_of_le mem _ (args_slot_inBounds argsPtr n slotIdx mem.sizeBytes hslotLt S.inBounds S.noWrap)
  refine ⟨?_, by rw [hbvar]; exact hleaf.2⟩
  unfold byteExecRaw
  rw [decode_r2_inst_rev_closed]
  simp only [r2InstRevClosedInstrs, byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.reduceBEq,
    u32_expr_addr_step, beq_self_eq_true, ↓reduceIte,
    heff24, hload24, hle_false, boolToU32_false_ne_zero, Bool.false_eq_true,
    heff0, hload0, htag0, boolToU32_true_ne_zero, heff4, hload4, ha,
    henv, decode_r2_subst_bvar_leaf, popArgs, List.nil_append, List.cons_append,
    r2SubstBvarLeafInstrs, hltb, hklt, hslotEq, eff_zero, hloadSlot, takeResults]

/--
  **Flagship Theorem (`expr_instantiate_rev_bvar_subst_refines`)**:
  For `e = BVar(idx)` with `idx < n` and `n ≥ 2`, real compiled Wasm32
  `$expr_instantiate_rev(e, args_ptr, n)` returns `[args[n - 1 - idx]]` directly
  with ZERO memory writes, refining `Spec.VExpr.instantiateRevClosed S.denotes 0 (A.denote e)`!
-/
theorem expr_instantiate_rev_bvar_subst_refines {mem : ByteMem} (A : ExprArena mem) (env : ModuleEnv)
    (e argsPtr n : UInt32) (S : ArgsSlice mem A argsPtr n)
    (hv : A.valid e) (idx : UInt32) (hbvar : A.denote e = .bvar idx.toNat)
    (hge2 : 2 ≤ n.toNat) (hlt : idx.toNat < n.toNat)
    (globals : Nat → UInt32) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    let slotIdx := n.toNat - 1 - idx.toNat
    let res := mem.read32 (argsPtr + (UInt32.ofNat slotIdx <<< 2))
    byteExecRaw env 60 rawBody_expr_instantiate_rev [e, argsPtr, n] globals mem =
      some ([res], globals, mem) ∧
    A.denote res = Spec.VExpr.instantiateRevClosed S.denotes 0 (A.denote e) := by
  intro slotIdx res
  have hn0 : n ≠ 0 := fun h => by subst h; simp at hge2
  have hn1 : n ≠ 1 := fun h => by subst h; simp at hge2
  have hbn0 : (n == 0) = false := beq_false_of_ne hn0
  have hbn1 : (n == 1) = false := beq_false_of_ne hn1
  have he := A.valid_bound e hv
  have hspec := A.node_spec e hv
  rw [hbvar] at hspec
  obtain ⟨htag0, haEq⟩ := hspec
  have ha : mem.read32 (exprAddr e + 4) = idx :=
    UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq haEq)
  have hlbrNe0 : mem.read32 (exprAddr e + 24) ≠ 0 := fun hz => by
    have hl := A.lbr_sound e hv; rw [hbvar, hz] at hl; simp [Spec.VExpr.looseBVarRange] at hl
  have hlbrEq0 : (mem.read32 (exprAddr e + 24) == 0) = false := beq_false_of_ne hlbrNe0
  have hltb : decide (idx < n) = true := by
    rw [decide_eq_true_iff, UInt32.lt_iff_toNat_lt]; exact hlt
  have hslotEq := args_slot_addr_eq argsPtr n idx hlt S.noWrap
  have hslotLt : slotIdx < n.toNat := by omega
  have hloadSlot : mem.load32 (argsPtr + (UInt32.ofNat (n.toNat - 1 - idx.toNat) <<< 2)) = some res :=
    mem_load32_of_le mem _ (args_slot_inBounds argsPtr n slotIdx mem.sizeBytes hslotLt S.inBounds S.noWrap)
  have heff0 : effectiveAddr (exprAddr e) 0 = some (exprAddr e) := eff_zero (exprAddr e)
  have heff4 : effectiveAddr (exprAddr e) 4 = some (exprAddr e + 4) :=
    exprAddr_effectiveAddr e 4 he (by decide)
  have heff24 : effectiveAddr (exprAddr e) 24 = some (exprAddr e + 24) :=
    exprAddr_effectiveAddr e 24 he (by decide)
  have hload0 : mem.load32 (exprAddr e) = some (mem.read32 (exprAddr e)) := by
    have h := exprField_inBounds e 0 he (by decide) mem hmem
    simpa using mem_load32_of_le mem (exprAddr e) (by simpa using h)
  have hload4 : mem.load32 (exprAddr e + 4) = some (mem.read32 (exprAddr e + 4)) :=
    mem_load32_of_le mem (exprAddr e + 4) (exprField_inBounds e 4 he (by decide) mem hmem)
  have hload24 : mem.load32 (exprAddr e + 24) = some (mem.read32 (exprAddr e + 24)) :=
    mem_load32_of_le mem (exprAddr e + 24) (exprField_inBounds e 24 he (by decide) mem hmem)
  constructor
  · unfold byteExecRaw
    rw [decode_expr_instantiate_rev]
    simp only [exprInstantiateRevInstrs, byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.reduceBEq,
      hbn0, hbn1, boolToU32_false_ne_zero, Bool.false_eq_true, ↓reduceIte,
      u32_expr_addr_step, beq_self_eq_true, heff24, hload24, hlbrEq0,
      heff0, hload0, htag0, boolToU32_true_ne_zero, heff4, hload4, ha,
      hltb, hslotEq, eff_zero, hloadSlot]
  · rw [hbvar]
    have hden := S.elem_denote slotIdx hslotLt
    simp only [Spec.VExpr.instantiateRevClosed, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
      S.len_eq, hlt, ↓reduceDIte]
    exact hden

/--
  **Flagship Theorem (`expr_abstract1_fvar_ne_refines`)**:
  For `e = FVar(fid)` with `fid ≠ fvar_id`, real compiled Wasm32 `$expr_abstract1(e, fvar_id)`
  returns `[e]` unchanged with ZERO memory writes, refining `Spec.VExpr.abstract1At`!
-/
theorem expr_abstract1_fvar_ne_refines {mem : ByteMem} (A : ExprArena mem) (env : ModuleEnv)
    (e fid fvarId : UInt32) (hv : A.valid e) (hfvar : A.denote e = .fvar fid) (hne : fid ≠ fvarId)
    (globals : Nat → UInt32) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 40 rawBody_expr_abstract1 [e, fvarId] globals mem =
      some ([e], globals, mem) ∧
    A.denote e = (A.denote e).abstract1At fvarId 0 := by
  refine ⟨?_, by rw [hfvar]; simp [Spec.VExpr.abstract1At, hne]⟩
  have he := A.valid_bound e hv
  have hspec := A.node_spec e hv
  rw [hfvar] at hspec
  obtain ⟨htag1, haEq⟩ := hspec
  have hfvBit : ((mem.read32 (exprAddr e + 28) &&& 1) != 0) = true := by
    have h := A.hasFVar_sound e hv; rw [hfvar] at h; exact h
  have hfvNe0 : (mem.read32 (exprAddr e + 28) &&& 1) ≠ 0 := bne_iff_ne.mp hfvBit
  have hfvEq0 : ((mem.read32 (exprAddr e + 28) &&& 1) == 0) = false := beq_false_of_ne hfvNe0
  have hneBeq : (fid == fvarId) = false := beq_false_of_ne hne
  have heff0 : effectiveAddr (exprAddr e) 0 = some (exprAddr e) := eff_zero (exprAddr e)
  have heff4 : effectiveAddr (exprAddr e) 4 = some (exprAddr e + 4) :=
    exprAddr_effectiveAddr e 4 he (by decide)
  have heff28 : effectiveAddr (exprAddr e) 28 = some (exprAddr e + 28) :=
    exprAddr_effectiveAddr e 28 he (by decide)
  have hload0 : mem.load32 (exprAddr e) = some (mem.read32 (exprAddr e)) := by
    have h := exprField_inBounds e 0 he (by decide) mem hmem
    simpa using mem_load32_of_le mem (exprAddr e) (by simpa using h)
  have hload4 : mem.load32 (exprAddr e + 4) = some (mem.read32 (exprAddr e + 4)) :=
    mem_load32_of_le mem (exprAddr e + 4) (exprField_inBounds e 4 he (by decide) mem hmem)
  have hload28 : mem.load32 (exprAddr e + 28) = some (mem.read32 (exprAddr e + 28)) :=
    mem_load32_of_le mem (exprAddr e + 28) (exprField_inBounds e 28 he (by decide) mem hmem)
  unfold byteExecRaw
  rw [decode_expr_abstract1]
  simp only [exprAbstract1Instrs, byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.reduceBEq,
    u32_expr_addr_step, beq_self_eq_true, ↓reduceIte,
    heff28, hload28, hfvEq0, boolToU32_false_ne_zero, Bool.false_eq_true,
    heff0, hload0, htag1, boolToU32_true_ne_zero, heff4, hload4, haEq, hneBeq]

-- =============================================================================
-- 5. Modular Constructor-Delegation Theorems (BVar Shift-Down / Lift / FVar→BVar)
-- =============================================================================

/--
  Modular refinement contract for `$expr_mk_bvar` (Obligation E2.5):
  When called with index `idx`, `$expr_mk_bvar(idx)` terminates with a valid ExprId `resId`
  whose denotation in the resulting extended arena `arena'` is `Spec.VExpr.bvar idx.toNat`.
-/
structure MkBVarSpec (env : ModuleEnv) (idx : UInt32) (globals : Nat → UInt32) (mem : ByteMem) where
  spec       : FuncSpec
  body       : FuncBody
  env_eq     : env ExprSubst.FuncId.expr_mk_bvar = some spec
  params_eq  : spec.numParams = 1
  results_eq : spec.numResults = 1
  decode_eq  : Decode.decodeBody spec.rawBytes = some body
  fuelReq    : Nat
  resId      : UInt32
  resLocs    : Nat → UInt32
  globals'   : Nat → UInt32
  mem'       : ByteMem
  arena'     : ExprArena mem'
  res_valid  : arena'.valid resId
  res_denote : arena'.denote resId = .bvar idx.toNat
  body_ok    : ∀ f, fuelReq ≤ f →
    byteEvalInstrs env f body.instrs
      { locals := initLocals [idx], globals := globals, mem := mem, stack := [] } =
    .ok .ret { locals := resLocs, globals := globals', mem := mem', stack := [resId] }

/--
  **Flagship Theorem (`expr_instantiate1_bvar_succ_refines`)**:
  For `e = BVar(k + 1)`, real compiled Wasm32 `$expr_instantiate1(e, subst)` shifts the index
  down by 1 via `$expr_mk_bvar(k)`, returning `resId` with `arena'.denote resId = .bvar k`,
  matching `Spec.VExpr.instantiate1At (A.denote subst) 0 (.bvar (k + 1))`!
-/
theorem expr_instantiate1_bvar_succ_refines {mem : ByteMem} (A : ExprArena mem) (env : ModuleEnv)
    (e subst : UInt32) (hv : A.valid e) (k : UInt32) (hk : k.toNat + 1 < 2 ^ 32)
    (hbvar : A.denote e = .bvar (k.toNat + 1))
    (globals : Nat → UInt32) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes)
    (hmk : MkBVarSpec env k globals mem) :
    byteExecRaw env (hmk.fuelReq + 40) rawBody_expr_instantiate1 [e, subst] globals mem =
      some ([hmk.resId], hmk.globals', hmk.mem') ∧
    hmk.arena'.denote hmk.resId = Spec.VExpr.instantiate1At (A.denote subst) 0 (A.denote e) := by
  have hkp1_toNat : (k + 1).toNat = k.toNat + 1 := by
    rw [UInt32.toNat_add]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1]; exact Nat.mod_eq_of_lt hk
  have he := A.valid_bound e hv
  have hspec := A.node_spec e hv
  rw [hbvar] at hspec
  obtain ⟨htag0, haEq⟩ := hspec
  have ha : mem.read32 (exprAddr e + 4) = k + 1 :=
    UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
      (show (mem.read32 (exprAddr e + 4)).toNat = (k + 1).toNat by rw [haEq, hkp1_toNat]))
  have hkp1Ne0 : k + 1 ≠ 0 := fun h => by
    have : (k + 1).toNat = 0 := by rw [h]; rfl
    omega
  have hkp1Eq0 : ((k + 1) == 0) = false := beq_false_of_ne hkp1Ne0
  have hsubK : (k + 1) - 1 = k := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have h1 : (1 : UInt32).toNat = 1 := rfl
    change ((k + 1) - 1).toNat = k.toNat
    rw [u32_sub_toNat (by rw [hkp1_toNat, h1]; omega), hkp1_toNat, h1]
    omega
  have hlbrNe0 : mem.read32 (exprAddr e + 24) ≠ 0 := fun hz => by
    have hl := A.lbr_sound e hv; rw [hbvar, hz] at hl; simp [Spec.VExpr.looseBVarRange] at hl
  have hlbrEq0 : (mem.read32 (exprAddr e + 24) == 0) = false := beq_false_of_ne hlbrNe0
  have heff0 : effectiveAddr (exprAddr e) 0 = some (exprAddr e) := eff_zero (exprAddr e)
  have heff4 : effectiveAddr (exprAddr e) 4 = some (exprAddr e + 4) :=
    exprAddr_effectiveAddr e 4 he (by decide)
  have heff24 : effectiveAddr (exprAddr e) 24 = some (exprAddr e + 24) :=
    exprAddr_effectiveAddr e 24 he (by decide)
  have hload0 : mem.load32 (exprAddr e) = some (mem.read32 (exprAddr e)) := by
    have h := exprField_inBounds e 0 he (by decide) mem hmem
    simpa using mem_load32_of_le mem (exprAddr e) (by simpa using h)
  have hload4 : mem.load32 (exprAddr e + 4) = some (mem.read32 (exprAddr e + 4)) :=
    mem_load32_of_le mem (exprAddr e + 4) (exprField_inBounds e 4 he (by decide) mem hmem)
  have hload24 : mem.load32 (exprAddr e + 24) = some (mem.read32 (exprAddr e + 24)) :=
    mem_load32_of_le mem (exprAddr e + 24) (exprField_inBounds e 24 he (by decide) mem hmem)
  refine ⟨?_, by rw [hbvar, hmk.res_denote]; simp [Spec.VExpr.instantiate1At]⟩
  unfold byteExecRaw
  rw [decode_expr_instantiate1]
  simp only [exprInstantiate1Instrs, byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD,
    List.getElem?_cons_zero, Option.getD_some, Nat.reduceBEq,
    u32_expr_addr_step, beq_self_eq_true, ↓reduceIte,
    heff24, hload24, hlbrEq0, boolToU32_false_ne_zero, Bool.false_eq_true,
    heff0, hload0, htag0, boolToU32_true_ne_zero, heff4, hload4, ha, hkp1Eq0, hsubK,
    hmk.env_eq, hmk.decode_eq, hmk.params_eq, popArgs, List.nil_append]
  rw [hmk.body_ok _ (by omega)]
  simp only [hmk.results_eq, takeResults, List.cons_append, List.nil_append]

/--
  **Flagship Theorem (`r2_subst_bvar_leaf_shift_refines`)**:
  For `depth + n ≤ idx`, real compiled Wasm32 `$r2_subst_bvar_leaf(e, idx, args_ptr, n, depth)`
  shifts the index down by `n` via `$expr_mk_bvar(idx - n)`, matching
  `Spec.VExpr.instantiateRevClosed args depth.toNat (.bvar idx.toNat) = .bvar (idx.toNat - n.toNat)`!
-/
theorem r2_subst_bvar_leaf_shift_refines (env : ModuleEnv)
    (e idx argsPtr n depth : UInt32) (args : List Spec.VExpr) (hlen : args.length = n.toNat)
    (hge : depth.toNat + n.toNat ≤ idx.toNat)
    (globals : Nat → UInt32) (mem : ByteMem)
    (hmk : MkBVarSpec env (idx - n) globals mem) :
    byteExecRaw env (hmk.fuelReq + 40) rawBody_r2_subst_bvar_leaf [e, idx, argsPtr, n, depth] globals mem =
      some ([hmk.resId], hmk.globals', hmk.mem') ∧
    hmk.arena'.denote hmk.resId = Spec.VExpr.instantiateRevClosed args depth.toNat (.bvar idx.toNat) := by
  have hnotlt1 : ¬(idx.toNat < depth.toNat) := by omega
  have hlt1 : decide (idx < depth) = false := by
    rw [decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt]; exact hnotlt1
  have hk_toNat : (idx - depth).toNat = idx.toNat - depth.toNat := u32_sub_toNat (by omega)
  have hnotlt2 : ¬(idx.toNat - depth.toNat < n.toNat) := by omega
  have hlt2 : decide (idx - depth < n) = false := by
    rw [decide_eq_false_iff_not, UInt32.lt_iff_toNat_lt, hk_toNat]; exact hnotlt2
  have hsubN : (idx - n).toNat = idx.toNat - n.toNat := u32_sub_toNat (by omega)
  refine ⟨?_, ?_⟩
  · unfold byteExecRaw
    rw [decode_r2_subst_bvar_leaf]
    simp only [r2SubstBvarLeafInstrs, byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.reduceBEq,
      hlt1, boolToU32_false_ne_zero, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, hlt2, hmk.env_eq, hmk.decode_eq, hmk.params_eq, popArgs, List.nil_append]
    rw [hmk.body_ok _ (by omega)]
    simp only [hmk.results_eq, takeResults, List.cons_append, List.nil_append]
  · rw [hmk.res_denote, hsubN]
    simp only [Spec.VExpr.instantiateRevClosed, hnotlt1, ↓reduceIte, hlen, hnotlt2, ↓reduceDIte]

end Proofs.SubstSound
