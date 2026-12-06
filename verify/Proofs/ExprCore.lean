import Kernel
import Generated.ExprSubstBytes
import Proofs.SetError

/-!
  `Proofs.ExprCore` — **End-to-End Kernel Soundness Obligation E1: `Expr` Arena
  Denotational Refinement & Closedness Soundness**.

  Contribution toward the Top-Level Kernel Soundness Law:
  > Every declaration accepted by `build/lean_kernel_wasi.wasm` is valid under an
  > independent Lean4Lean-style formal specification of Lean's type theory.

  Discharged Obligations in this module (mechanically tied to `build/lean_kernel_wasi.wasm`
  via `Generated.ExprSubst.wasmSha256 = Generated.wasmSha256`):
  - **E1.1 (Independent Specification)**: Defines the independent mathematical `MathExpr`
    inductive type (`bvar`, `fvar`, `sort`, `const`, `app`, `lam`, `forallE`, `letE`,
    `litNat`, `litStr`, `proj`, `mdata`), `looseBVarRange`, `containsFVar`, `isClosed`,
    and independent `liftBVars` / `instantiate1At` / `instantiateRevClosed` / `abstract1At`
    operations with their algebraic invariance laws.
  - **E1.2 (Arena Denotational Refinement)**: Defines `ExprArena mem` tying raw Wasm32
    linear memory (`0x06800000 .. 0x2E7FFFF0`, 32 bytes/node) to `MathExpr` with exact
    `lbr_sound` and `hasFVar_sound` invariants.
  - **E1.3 (Exact Accessor & Closedness Verification)**: Decodes by `rfl` and proves
    functional semantic refinement (zero memory writes, exact field/predicate semantics)
    of all 15 compiled Wasm32 functions:
    - Checker accessors (7): `$chk_expr_tag`, `$chk_expr_a`, `$chk_expr_b`,
      `$chk_expr_c`, `$chk_expr_d`, `$chk_expr_loose_bvar`, `$chk_expr_flags`
    - Reducer accessors (7): `$r2_expr_tag`, `$r2_expr_a`, `$r2_expr_b`,
      `$r2_expr_c`, `$r2_expr_d`, `$r2_expr_lbr`, `$r2_expr_flags`
    - Closedness predicate (1): `$chk_is_closed` (soundness AND completeness: returns `[1]`
      iff `(A.denote e).isClosed`, with zero memory writes).

  Remaining Obligations toward End-to-End Soundness (tracked for subsequent phases):
  - Prove `ExprArena` preservation under `$expr_alloc_node` / `$expr_intern` / `$expr_mk_*`
    constructors (including `lbr` and `has_fvar` computation soundness).
  - Unify byte/word linear-memory views (`read8`/`read32` aliasing) in `Wasm.Eval`.
-/

namespace Proofs.ExprCore

open Wasm Kernel Generated Generated.ExprSubst Proofs.SetError

/-- Mechanical SHA-256 lock: `ExprSubstBytes` and `KernelBytes` come from the exact same binary. -/
theorem exprSubst_sha256_matches_kernel :
    Generated.ExprSubst.wasmSha256 = Generated.wasmSha256 := rfl

-- =============================================================================
-- 1. Expr Arena Memory Layout & Address Arithmetic
-- =============================================================================

/-- Expr Arena base address (`wat/00_header.wat`, `wat/01_core.wat`): `0x06800000`. -/
def exprArenaStart : Nat := 0x06800000

/-- Expr Arena pre-canary (`0x067FFFFC`) and post-canary (`0x2E7FFFFC`). -/
def exprCanaryPre  : UInt32 := 0x067FFFFC
def exprCanaryPost : UInt32 := 0x2E7FFFFC

/-- Each Expr node occupies 32 bytes (`e << 5`), so `id < 20,971,519` stays strictly
    below the post-canary at `0x2E7FFFFC` (`0x06800000 + 20971519 * 32 = 0x2E7FFFE0`). -/
def exprMaxEntries : Nat := 20971519

/-- Base byte address of Expr node `e` in linear memory. -/
def exprAddr (e : UInt32) : UInt32 :=
  (0x06800000 : UInt32) + (e <<< 5)

theorem exprShift5_eq (e : UInt32) :
    e <<< (5 &&& 31 : UInt32) = e <<< 5 := rfl

theorem exprShift_toNat (e : UInt32) (he : e.toNat < exprMaxEntries) :
    (e <<< (5 : UInt32)).toNat = e.toNat * 32 := by
  rw [UInt32.toNat_shiftLeft]
  have h5 : (5 : UInt32).toNat % 32 = 5 := by decide
  rw [h5]
  unfold exprMaxEntries at he
  omega

theorem exprAddr_toNat (e : UInt32) (he : e.toNat < exprMaxEntries) :
    (exprAddr e).toNat = exprArenaStart + e.toNat * 32 := by
  unfold exprAddr exprArenaStart
  rw [UInt32.toNat_add, exprShift_toNat e he]
  have hbase : (0x06800000 : UInt32).toNat = 0x06800000 := by decide
  rw [hbase]
  unfold exprMaxEntries at he
  omega

theorem exprField_addr_eq (e off : UInt32) :
    ((0x06800000 : UInt32) + off) + (e <<< (5 &&& 31 : UInt32)) = exprAddr e + off := by
  unfold exprAddr
  rw [exprShift5_eq, UInt32.add_assoc, UInt32.add_comm off (e <<< 5), ← UInt32.add_assoc]

theorem exprField_toNat (e off : UInt32) (he : e.toNat < exprMaxEntries) (hoff : off.toNat ≤ 28) :
    (exprAddr e + off).toNat = exprArenaStart + e.toNat * 32 + off.toNat := by
  rw [UInt32.toNat_add, exprAddr_toNat e he]
  unfold exprArenaStart exprMaxEntries at *
  omega

theorem exprField_inBounds (e off : UInt32) (he : e.toNat < exprMaxEntries) (hoff : off.toNat ≤ 28)
    (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    (exprAddr e + off).toNat + 4 ≤ mem.sizeBytes := by
  rw [exprField_toNat e off he hoff]
  unfold exprArenaStart exprMaxEntries Kernel.memSizeBytes at *
  omega

theorem exprField_effectiveAddr_zero (e off : UInt32) :
    effectiveAddr (exprAddr e + off) 0 = some (exprAddr e + off) := by
  unfold effectiveAddr
  have hlt : (0 : UInt32).toNat + (exprAddr e + off).toNat < 2 ^ 32 := by
    have h0 : (0 : UInt32).toNat = 0 := rfl
    have h1 : (exprAddr e + off).toNat < 2 ^ 32 := (exprAddr e + off).toBitVec.isLt
    omega
  simp only [hlt, ↓reduceIte, UInt32.zero_add]

theorem exprAddr_effectiveAddr (e off : UInt32) (he : e.toNat < exprMaxEntries) (hoff : off.toNat ≤ 28) :
    effectiveAddr (exprAddr e) off = some (exprAddr e + off) := by
  unfold effectiveAddr
  have ha := exprAddr_toNat e he
  have hlt : off.toNat + (exprAddr e).toNat < 2 ^ 32 := by
    rw [ha]; unfold exprArenaStart exprMaxEntries at *; omega
  simp only [hlt, ↓reduceIte, UInt32.add_comm off (exprAddr e)]

theorem exprField_not_canary (e off : UInt32) (he : e.toNat < exprMaxEntries) (hoff : off.toNat ≤ 28) :
    exprAddr e + off ∉ Kernel.canaryAddrs := by
  have hto := exprField_toNat e off he hoff
  have hlo : 0x06800000 ≤ (exprAddr e + off).toNat := by
    rw [hto]; unfold exprArenaStart; omega
  have hhi : (exprAddr e + off).toNat < 0x2E7FFFFC := by
    rw [hto]; unfold exprArenaStart exprMaxEntries at *; omega
  intro hmem
  unfold Kernel.canaryAddrs at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals (rw [h] at hlo hhi; revert hlo hhi; decide)

-- =============================================================================
-- 2. Mathematical `MathExpr` Type, Loose BVar Range, FVar & Substitution Specs
-- =============================================================================

/-- Mathematical Lean 4 expression AST corresponding to the 12 Expr tags (0..11) in `wat/01_core.wat`. -/
inductive MathExpr where
  | bvar    (idx : Nat)                                       -- tag 0
  | fvar    (id : UInt32)                                     -- tag 1
  | sort    (lvl : UInt32)                                    -- tag 2
  | const   (name lvlsOff lvlsLen : UInt32)                   -- tag 3
  | app     (fn arg : MathExpr)                               -- tag 4
  | lam     (name : UInt32) (dom body : MathExpr) (binfo : UInt32)     -- tag 5
  | forallE (name : UInt32) (dom body : MathExpr) (binfo : UInt32)     -- tag 6
  | letE    (name : UInt32) (ty val body : MathExpr)          -- tag 7
  | litNat  (a b c : UInt32)                                  -- tag 8
  | litStr  (strOff : UInt32)                                 -- tag 9
  | proj    (sname idx : UInt32) (inner : MathExpr)           -- tag 10
  | mdata   (inner : MathExpr)                                -- tag 11
  deriving Repr, DecidableEq

/-- Tag code of a `MathExpr` constructor in the Wasm32 Expr Arena. -/
def MathExpr.tag : MathExpr → UInt32
  | .bvar _          => 0
  | .fvar _          => 1
  | .sort _          => 2
  | .const _ _ _     => 3
  | .app _ _         => 4
  | .lam _ _ _ _     => 5
  | .forallE _ _ _ _ => 6
  | .letE _ _ _ _    => 7
  | .litNat _ _ _    => 8
  | .litStr _        => 9
  | .proj _ _ _      => 10
  | .mdata _         => 11

/-- Strict upper bound on loose de Bruijn indices occurring in `e` (`lbr`). -/
def MathExpr.looseBVarRange : MathExpr → Nat
  | .bvar idx        => idx + 1
  | .fvar _          => 0
  | .sort _          => 0
  | .const _ _ _     => 0
  | .app fn arg      => Nat.max fn.looseBVarRange arg.looseBVarRange
  | .lam _ d b _     => Nat.max d.looseBVarRange (b.looseBVarRange - 1)
  | .forallE _ d b _ => Nat.max d.looseBVarRange (b.looseBVarRange - 1)
  | .letE _ ty v b   => Nat.max (Nat.max ty.looseBVarRange v.looseBVarRange) (b.looseBVarRange - 1)
  | .litNat _ _ _    => 0
  | .litStr _        => 0
  | .proj _ _ inner  => inner.looseBVarRange
  | .mdata inner     => inner.looseBVarRange

/-- Boolean predicate: does `e` contain any free variable (`FVar`)? -/
def MathExpr.containsFVar : MathExpr → Bool
  | .bvar _          => false
  | .fvar _          => true
  | .sort _          => false
  | .const _ _ _     => false
  | .app fn arg      => fn.containsFVar || arg.containsFVar
  | .lam _ d b _     => d.containsFVar || b.containsFVar
  | .forallE _ d b _ => d.containsFVar || b.containsFVar
  | .letE _ ty v b   => ty.containsFVar || v.containsFVar || b.containsFVar
  | .litNat _ _ _    => false
  | .litStr _        => false
  | .proj _ _ inner  => inner.containsFVar
  | .mdata inner     => inner.containsFVar

/-- A `MathExpr` is closed (in the Lean 4 checker sense) iff it has no loose BVars and no FVars. -/
def MathExpr.isClosed (e : MathExpr) : Prop :=
  e.looseBVarRange = 0 ∧ e.containsFVar = false

/-- Pure mathematical lifting of loose de Bruijn indices `≥ start` by `delta`. -/
def MathExpr.liftBVars (start delta : Nat) : MathExpr → MathExpr
  | .bvar idx        => if idx < start then .bvar idx else .bvar (idx + delta)
  | .fvar id         => .fvar id
  | .sort lvl        => .sort lvl
  | .const n o l     => .const n o l
  | .app fn arg      => .app (fn.liftBVars start delta) (arg.liftBVars start delta)
  | .lam n d b bi    => .lam n (d.liftBVars start delta) (b.liftBVars (start + 1) delta) bi
  | .forallE n d b bi => .forallE n (d.liftBVars start delta) (b.liftBVars (start + 1) delta) bi
  | .letE n ty v b   => .letE n (ty.liftBVars start delta) (v.liftBVars start delta) (b.liftBVars (start + 1) delta)
  | .litNat a b c    => .litNat a b c
  | .litStr s        => .litStr s
  | .proj s i inner  => .proj s i (inner.liftBVars start delta)
  | .mdata inner     => .mdata (inner.liftBVars start delta)

/-- Pure mathematical single-variable substitution at `depth` (closed `val` case). -/
def MathExpr.instantiate1At (val : MathExpr) (depth : Nat) : MathExpr → MathExpr
  | .bvar idx        =>
    if idx < depth then .bvar idx
    else if idx = depth then val.liftBVars 0 depth
    else .bvar (idx - 1)
  | .fvar id         => .fvar id
  | .sort lvl        => .sort lvl
  | .const n o l     => .const n o l
  | .app fn arg      => .app (MathExpr.instantiate1At val depth fn) (MathExpr.instantiate1At val depth arg)
  | .lam n d b bi    => .lam n (MathExpr.instantiate1At val depth d) (MathExpr.instantiate1At val (depth + 1) b) bi
  | .forallE n d b bi => .forallE n (MathExpr.instantiate1At val depth d) (MathExpr.instantiate1At val (depth + 1) b) bi
  | .letE n ty v b   => .letE n (MathExpr.instantiate1At val depth ty) (MathExpr.instantiate1At val depth v) (MathExpr.instantiate1At val (depth + 1) b)
  | .litNat a b c    => .litNat a b c
  | .litStr s        => .litStr s
  | .proj s i inner  => .proj s i (MathExpr.instantiate1At val depth inner)
  | .mdata inner     => .mdata (MathExpr.instantiate1At val depth inner)

/-- Pure mathematical reverse-list batch substitution for closed `args` at `depth`:
    substitutes `BVar(depth + k) ↦ args[n - 1 - k]` for `0 ≤ k < n`, shifts `≥ depth + n` down by `n`. -/
def MathExpr.instantiateRevClosed (args : List MathExpr) (depth : Nat) : MathExpr → MathExpr
  | .bvar idx        =>
    if idx < depth then .bvar idx
    else
      let k := idx - depth
      if h : k < args.length then args[args.length - 1 - k]'(by omega)
      else .bvar (idx - args.length)
  | .fvar id         => .fvar id
  | .sort lvl        => .sort lvl
  | .const n o l     => .const n o l
  | .app fn arg      => .app (MathExpr.instantiateRevClosed args depth fn) (MathExpr.instantiateRevClosed args depth arg)
  | .lam n d b bi    => .lam n (MathExpr.instantiateRevClosed args depth d) (MathExpr.instantiateRevClosed args (depth + 1) b) bi
  | .forallE n d b bi => .forallE n (MathExpr.instantiateRevClosed args depth d) (MathExpr.instantiateRevClosed args (depth + 1) b) bi
  | .letE n ty v b   => .letE n (MathExpr.instantiateRevClosed args depth ty) (MathExpr.instantiateRevClosed args depth v) (MathExpr.instantiateRevClosed args (depth + 1) b)
  | .litNat a b c    => .litNat a b c
  | .litStr s        => .litStr s
  | .proj s i inner  => .proj s i (MathExpr.instantiateRevClosed args depth inner)
  | .mdata inner     => .mdata (MathExpr.instantiateRevClosed args depth inner)

/-- Pure mathematical single-FVar abstraction at `depth`. -/
def MathExpr.abstract1At (fvarId : UInt32) (depth : Nat) : MathExpr → MathExpr
  | .bvar idx        => .bvar idx
  | .fvar id         => if id = fvarId then .bvar depth else .fvar id
  | .sort lvl        => .sort lvl
  | .const n o l     => .const n o l
  | .app fn arg      => .app (fn.abstract1At fvarId depth) (arg.abstract1At fvarId depth)
  | .lam n d b bi    => .lam n (d.abstract1At fvarId depth) (b.abstract1At fvarId (depth + 1)) bi
  | .forallE n d b bi => .forallE n (d.abstract1At fvarId depth) (b.abstract1At fvarId (depth + 1)) bi
  | .letE n ty v b   => .letE n (ty.abstract1At fvarId depth) (v.abstract1At fvarId depth) (b.abstract1At fvarId (depth + 1))
  | .litNat a b c    => .litNat a b c
  | .litStr s        => .litStr s
  | .proj s i inner  => .proj s i (inner.abstract1At fvarId depth)
  | .mdata inner     => .mdata (inner.abstract1At fvarId depth)

/-- Mathematical invariance: `lbr(e) ≤ start → liftBVars start delta e = e`. -/
theorem MathExpr.liftBVars_of_lbr_le (delta : Nat) :
    ∀ (e : MathExpr) (start : Nat), e.looseBVarRange ≤ start → e.liftBVars start delta = e
  | .bvar idx, start, h => by
    simp only [looseBVarRange] at h
    have hlt : idx < start := by omega
    simp [liftBVars, hlt]
  | .fvar _, _, _ | .sort _, _, _ | .const _ _ _, _, _ | .litNat _ _ _, _, _ | .litStr _, _, _ => rfl
  | .app fn arg, start, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [liftBVars, liftBVars_of_lbr_le delta fn start h.1, liftBVars_of_lbr_le delta arg start h.2]
  | .lam n d b bi, start, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [liftBVars, liftBVars_of_lbr_le delta d start h.1, liftBVars_of_lbr_le delta b (start + 1) (by omega)]
  | .forallE n d b bi, start, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [liftBVars, liftBVars_of_lbr_le delta d start h.1, liftBVars_of_lbr_le delta b (start + 1) (by omega)]
  | .letE n ty v b, start, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [liftBVars, liftBVars_of_lbr_le delta ty start h.1.1, liftBVars_of_lbr_le delta v start h.1.2,
      liftBVars_of_lbr_le delta b (start + 1) (by omega)]
  | .proj s i inner, start, h => by
    simp only [looseBVarRange] at h
    simp [liftBVars, liftBVars_of_lbr_le delta inner start h]
  | .mdata inner, start, h => by
    simp only [looseBVarRange] at h
    simp [liftBVars, liftBVars_of_lbr_le delta inner start h]

/-- Mathematical invariance: `lbr(e) ≤ depth → instantiate1At val depth e = e`. -/
theorem MathExpr.instantiate1At_of_lbr_le (val : MathExpr) :
    ∀ (e : MathExpr) (depth : Nat), e.looseBVarRange ≤ depth → MathExpr.instantiate1At val depth e = e
  | .bvar idx, depth, h => by
    simp only [looseBVarRange] at h
    have hlt : idx < depth := by omega
    simp [instantiate1At, hlt]
  | .fvar _, _, _ | .sort _, _, _ | .const _ _ _, _, _ | .litNat _ _ _, _, _ | .litStr _, _, _ => rfl
  | .app fn arg, depth, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [instantiate1At, instantiate1At_of_lbr_le val fn depth h.1, instantiate1At_of_lbr_le val arg depth h.2]
  | .lam n d b bi, depth, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [instantiate1At, instantiate1At_of_lbr_le val d depth h.1, instantiate1At_of_lbr_le val b (depth + 1) (by omega)]
  | .forallE n d b bi, depth, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [instantiate1At, instantiate1At_of_lbr_le val d depth h.1, instantiate1At_of_lbr_le val b (depth + 1) (by omega)]
  | .letE n ty v b, depth, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [instantiate1At, instantiate1At_of_lbr_le val ty depth h.1.1, instantiate1At_of_lbr_le val v depth h.1.2,
      instantiate1At_of_lbr_le val b (depth + 1) (by omega)]
  | .proj s i inner, depth, h => by
    simp only [looseBVarRange] at h
    simp [instantiate1At, instantiate1At_of_lbr_le val inner depth h]
  | .mdata inner, depth, h => by
    simp only [looseBVarRange] at h
    simp [instantiate1At, instantiate1At_of_lbr_le val inner depth h]

/-- Mathematical invariance: `lbr(e) ≤ depth → instantiateRevClosed args depth e = e`. -/
theorem MathExpr.instantiateRevClosed_of_lbr_le (args : List MathExpr) :
    ∀ (e : MathExpr) (depth : Nat), e.looseBVarRange ≤ depth → MathExpr.instantiateRevClosed args depth e = e
  | .bvar idx, depth, h => by
    simp only [looseBVarRange] at h
    have hlt : idx < depth := by omega
    simp [instantiateRevClosed, hlt]
  | .fvar _, _, _ | .sort _, _, _ | .const _ _ _, _, _ | .litNat _ _ _, _, _ | .litStr _, _, _ => rfl
  | .app fn arg, depth, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [instantiateRevClosed, instantiateRevClosed_of_lbr_le args fn depth h.1,
      instantiateRevClosed_of_lbr_le args arg depth h.2]
  | .lam n d b bi, depth, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [instantiateRevClosed, instantiateRevClosed_of_lbr_le args d depth h.1,
      instantiateRevClosed_of_lbr_le args b (depth + 1) (by omega)]
  | .forallE n d b bi, depth, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [instantiateRevClosed, instantiateRevClosed_of_lbr_le args d depth h.1,
      instantiateRevClosed_of_lbr_le args b (depth + 1) (by omega)]
  | .letE n ty v b, depth, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [instantiateRevClosed, instantiateRevClosed_of_lbr_le args ty depth h.1.1,
      instantiateRevClosed_of_lbr_le args v depth h.1.2,
      instantiateRevClosed_of_lbr_le args b (depth + 1) (by omega)]
  | .proj s i inner, depth, h => by
    simp only [looseBVarRange] at h
    simp [instantiateRevClosed, instantiateRevClosed_of_lbr_le args inner depth h]
  | .mdata inner, depth, h => by
    simp only [looseBVarRange] at h
    simp [instantiateRevClosed, instantiateRevClosed_of_lbr_le args inner depth h]

/-- Mathematical invariance: `¬containsFVar e → abstract1At fvarId depth e = e`. -/
theorem MathExpr.abstract1At_of_no_fvar (fvarId : UInt32) :
    ∀ (e : MathExpr) (depth : Nat), e.containsFVar = false → e.abstract1At fvarId depth = e
  | .bvar _, _, _ | .sort _, _, _ | .const _ _ _, _, _ | .litNat _ _ _, _, _ | .litStr _, _, _ => rfl
  | .fvar _, _, h => by simp [containsFVar] at h
  | .app fn arg, depth, h => by
    simp only [containsFVar, Bool.or_eq_false_iff] at h
    simp [abstract1At, abstract1At_of_no_fvar fvarId fn depth h.1, abstract1At_of_no_fvar fvarId arg depth h.2]
  | .lam n d b bi, depth, h => by
    simp only [containsFVar, Bool.or_eq_false_iff] at h
    simp [abstract1At, abstract1At_of_no_fvar fvarId d depth h.1, abstract1At_of_no_fvar fvarId b (depth + 1) h.2]
  | .forallE n d b bi, depth, h => by
    simp only [containsFVar, Bool.or_eq_false_iff] at h
    simp [abstract1At, abstract1At_of_no_fvar fvarId d depth h.1, abstract1At_of_no_fvar fvarId b (depth + 1) h.2]
  | .letE n ty v b, depth, h => by
    simp only [containsFVar, Bool.or_eq_false_iff] at h
    simp [abstract1At, abstract1At_of_no_fvar fvarId ty depth h.1.1,
      abstract1At_of_no_fvar fvarId v depth h.1.2, abstract1At_of_no_fvar fvarId b (depth + 1) h.2]
  | .proj s i inner, depth, h => by
    simp only [containsFVar] at h
    simp [abstract1At, abstract1At_of_no_fvar fvarId inner depth h]
  | .mdata inner, depth, h => by
    simp only [containsFVar] at h
    simp [abstract1At, abstract1At_of_no_fvar fvarId inner depth h]

-- =============================================================================
-- 3. `ExprArena` Memory Invariant (Denotation, `lbr`, `has_fvar`)
-- =============================================================================

/--
  Abstraction invariant for the Wasm32 Expr Arena (`0x06800000 .. 0x2E7FFFF0`, 32 bytes/node):
  Every valid ExprId `e` denotes a mathematical `MathExpr` whose:
  - tag word (`+0`) and fields `a, b, c, d` (`+4, +8, +12, +16`) match `denote e`,
  - `loose_bvar_range` word (`+24`) equals `(denote e).looseBVarRange`,
  - `flags` bit 0 (`+28` `& 1`) equals `(denote e).containsFVar`.
-/
structure ExprArena (mem : ByteMem) where
  valid         : UInt32 → Prop
  denote        : UInt32 → MathExpr
  valid_ne_zero : ∀ e, valid e → e ≠ 0
  valid_bound   : ∀ e, valid e → e.toNat < exprMaxEntries
  lbr_sound     : ∀ e, valid e → (mem.read32 (exprAddr e + 24)).toNat = (denote e).looseBVarRange
  hasFVar_sound : ∀ e, valid e → ((mem.read32 (exprAddr e + 28) &&& 1) != 0) = (denote e).containsFVar
  node_spec     : ∀ e, valid e →
    let base := exprAddr e
    let tag  := mem.read32 base
    let a    := mem.read32 (base + 4)
    let b    := mem.read32 (base + 8)
    let c    := mem.read32 (base + 12)
    let d    := mem.read32 (base + 16)
    match denote e with
    | .bvar idx => tag = 0 ∧ a.toNat = idx
    | .fvar fid => tag = 1 ∧ a = fid
    | .sort lvl => tag = 2 ∧ a = lvl
    | .const n o l => tag = 3 ∧ a = n ∧ b = o ∧ c = l
    | .app fn arg => tag = 4 ∧ valid a ∧ denote a = fn ∧ valid b ∧ denote b = arg
    | .lam n dom body bi => tag = 5 ∧ a = n ∧ valid b ∧ denote b = dom ∧ valid c ∧ denote c = body ∧ d = bi
    | .forallE n dom body bi => tag = 6 ∧ a = n ∧ valid b ∧ denote b = dom ∧ valid c ∧ denote c = body ∧ d = bi
    | .letE n ty val body => tag = 7 ∧ a = n ∧ valid b ∧ denote b = ty ∧ valid c ∧ denote c = val ∧ valid d ∧ denote d = body
    | .litNat la lb lc => tag = 8 ∧ a = la ∧ b = lb ∧ c = lc
    | .litStr s => tag = 9 ∧ a = s
    | .proj sn idx inner => tag = 10 ∧ a = sn ∧ b = idx ∧ valid c ∧ denote c = inner
    | .mdata inner => tag = 11 ∧ valid a ∧ denote a = inner

theorem ExprArena.tag_eq {mem : ByteMem} (A : ExprArena mem) (e : UInt32) (hv : A.valid e) :
    mem.read32 (exprAddr e) = (A.denote e).tag := by
  have h := A.node_spec e hv
  cases hd : A.denote e <;> simp [hd, MathExpr.tag] at h ⊢ <;> exact h.1

theorem ExprArena.lbr_eq_zero_iff {mem : ByteMem} (A : ExprArena mem) (e : UInt32) (hv : A.valid e) :
    mem.read32 (exprAddr e + 24) = 0 ↔ (A.denote e).looseBVarRange = 0 := by
  have h := A.lbr_sound e hv
  constructor
  · intro hz; rw [hz] at h; exact h.symm
  · intro hz
    have h0 : (mem.read32 (exprAddr e + 24)).toNat = 0 := by omega
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)

theorem ExprArena.hasFVar_eq_zero_iff {mem : ByteMem} (A : ExprArena mem) (e : UInt32) (hv : A.valid e) :
    (mem.read32 (exprAddr e + 28) &&& 1) = 0 ↔ (A.denote e).containsFVar = false := by
  have h := A.hasFVar_sound e hv
  constructor
  · intro hz; rw [hz] at h; exact h.symm
  · intro hf
    rw [hf] at h
    exact Decidable.byContradiction fun hne => by
      have ht : ((mem.read32 (exprAddr e + 28) &&& 1) != 0) = true := bne_iff_ne.mpr hne
      rw [ht] at h; cases h

-- =============================================================================
-- 4. Exact Decoded ASTs of All 15 Expr Accessors & Predicates (Proved by `rfl`!)
-- =============================================================================

/-- Common instruction pattern for single-field Expr arena accessors at `0x06800000 + off`. -/
def exprFieldGetterInstrs (basePlusOff : UInt32) : List Instr := [
  .i32Const basePlusOff, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0
]

theorem decode_chk_expr_tag :
    Decode.decodeBody rawBody_chk_expr_tag = some { numLocals := 0, instrs := exprFieldGetterInstrs 0x06800000 } := by rfl
theorem decode_chk_expr_a :
    Decode.decodeBody rawBody_chk_expr_a = some { numLocals := 0, instrs := exprFieldGetterInstrs 0x06800004 } := by rfl
theorem decode_chk_expr_b :
    Decode.decodeBody rawBody_chk_expr_b = some { numLocals := 0, instrs := exprFieldGetterInstrs 0x06800008 } := by rfl
theorem decode_chk_expr_c :
    Decode.decodeBody rawBody_chk_expr_c = some { numLocals := 0, instrs := exprFieldGetterInstrs 0x0680000C } := by rfl
theorem decode_chk_expr_d :
    Decode.decodeBody rawBody_chk_expr_d = some { numLocals := 0, instrs := exprFieldGetterInstrs 0x06800010 } := by rfl
theorem decode_chk_expr_loose_bvar :
    Decode.decodeBody rawBody_chk_expr_loose_bvar = some { numLocals := 0, instrs := exprFieldGetterInstrs 0x06800018 } := by rfl
theorem decode_chk_expr_flags :
    Decode.decodeBody rawBody_chk_expr_flags = some { numLocals := 0, instrs := exprFieldGetterInstrs 0x0680001C } := by rfl

theorem decode_r2_expr_tag :
    Decode.decodeBody rawBody_r2_expr_tag = some { numLocals := 0, instrs := exprFieldGetterInstrs 0x06800000 } := by rfl
theorem decode_r2_expr_a :
    Decode.decodeBody rawBody_r2_expr_a = some { numLocals := 0, instrs := exprFieldGetterInstrs 0x06800004 } := by rfl
theorem decode_r2_expr_b :
    Decode.decodeBody rawBody_r2_expr_b = some { numLocals := 0, instrs := exprFieldGetterInstrs 0x06800008 } := by rfl
theorem decode_r2_expr_c :
    Decode.decodeBody rawBody_r2_expr_c = some { numLocals := 0, instrs := exprFieldGetterInstrs 0x0680000C } := by rfl
theorem decode_r2_expr_d :
    Decode.decodeBody rawBody_r2_expr_d = some { numLocals := 0, instrs := exprFieldGetterInstrs 0x06800010 } := by rfl
theorem decode_r2_expr_lbr :
    Decode.decodeBody rawBody_r2_expr_lbr = some { numLocals := 0, instrs := exprFieldGetterInstrs 0x06800018 } := by rfl
theorem decode_r2_expr_flags :
    Decode.decodeBody rawBody_r2_expr_flags = some { numLocals := 0, instrs := exprFieldGetterInstrs 0x0680001C } := by rfl

/-- Exact decoded AST of `$chk_is_closed` (func idx 218, 65 bytes) proved by `rfl`. -/
def chkIsClosedInstrs : List Instr := [
  .localGet 0, .i32Eqz,
  .ifElse .empty [
    .i32Const 12, .i32Const 0, .i32Const 0, .call Generated.FuncId.set_error,
    .i32Const 0, .ret
  ] [],
  .localGet 0, .call ExprSubst.FuncId.chk_expr_loose_bvar,
  .ifElse .empty [
    .i32Const 7, .localGet 0, .localGet 0, .call ExprSubst.FuncId.chk_expr_loose_bvar,
    .call Generated.FuncId.set_error,
    .i32Const 0, .ret
  ] [],
  .localGet 0, .call ExprSubst.FuncId.chk_expr_flags, .i32Const 1, .i32And,
  .ifElse .empty [
    .i32Const 7, .localGet 0, .i32Const 1, .call Generated.FuncId.set_error,
    .i32Const 0, .ret
  ] [],
  .i32Const 1
]

theorem decode_chk_is_closed :
    Decode.decodeBody rawBody_chk_is_closed = some { numLocals := 0, instrs := chkIsClosedInstrs } := by rfl

/-- Module environment extending `kernelEnv` with all 15 decoded `Expr` core accessors & predicates. -/
def exprCoreEnv : ModuleEnv := fun fidx =>
  if fidx == ExprSubst.FuncId.chk_expr_tag then some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag }
  else if fidx == ExprSubst.FuncId.chk_expr_a then some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a }
  else if fidx == ExprSubst.FuncId.chk_expr_b then some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_b }
  else if fidx == ExprSubst.FuncId.chk_expr_c then some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_c }
  else if fidx == ExprSubst.FuncId.chk_expr_d then some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_d }
  else if fidx == ExprSubst.FuncId.chk_expr_loose_bvar then some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_loose_bvar }
  else if fidx == ExprSubst.FuncId.chk_expr_flags then some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_flags }
  else if fidx == ExprSubst.FuncId.chk_is_closed then some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_is_closed }
  else if fidx == ExprSubst.FuncId.r2_expr_tag then some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag }
  else if fidx == ExprSubst.FuncId.r2_expr_a then some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_a }
  else if fidx == ExprSubst.FuncId.r2_expr_b then some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_b }
  else if fidx == ExprSubst.FuncId.r2_expr_c then some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_c }
  else if fidx == ExprSubst.FuncId.r2_expr_d then some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_d }
  else if fidx == ExprSubst.FuncId.r2_expr_lbr then some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_lbr }
  else if fidx == ExprSubst.FuncId.r2_expr_flags then some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_flags }
  else kernelEnv fidx

-- =============================================================================
-- 5. Exact Correctness & Memory Safety of All 14 Field Accessors
-- =============================================================================

/-- Generic exact operational theorem for any single-field Expr arena accessor. -/
theorem eval_exprFieldGetter
    (env : ModuleEnv) (fuel : Nat) (hfuel : 10 ≤ fuel)
    (e basePlusOff off : UInt32) (hbase : basePlusOff = 0x06800000 + off)
    (he : e.toNat < exprMaxEntries) (hoff : off.toNat ≤ 28)
    (globals : Nat → UInt32) (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteEvalInstrs env fuel (exprFieldGetterInstrs basePlusOff)
      { locals := initLocals [e], globals := globals, mem := mem, stack := [] } =
    .ok .normal {
      locals := initLocals [e]
      globals := globals
      mem := mem
      stack := [mem.read32 (exprAddr e + off)]
    } := by
  subst hbase
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 10 := ⟨fuel - 10, by omega⟩
  have hload : mem.load32 (exprAddr e + off) = some (mem.read32 (exprAddr e + off)) :=
    mem_load32_of_le mem (exprAddr e + off) (exprField_inBounds e off he hoff mem hmem)
  simp only [exprFieldGetterInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
    List.getElem?_cons_zero, Option.getD_some, exprField_addr_eq,
    exprField_effectiveAddr_zero, hload]

/-- Generic `byteExecRaw` wrapper for any decoded field accessor. -/
theorem byteExecRaw_exprFieldGetter
    (env : ModuleEnv) (fuel : Nat) (hfuel : 10 ≤ fuel)
    (raw : List UInt8) (basePlusOff off : UInt32) (hbase : basePlusOff = 0x06800000 + off)
    (hdec : Decode.decodeBody raw = some { numLocals := 0, instrs := exprFieldGetterInstrs basePlusOff })
    (e : UInt32) (he : e.toNat < exprMaxEntries) (hoff : off.toNat ≤ 28)
    (globals : Nat → UInt32) (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env fuel raw [e] globals mem = some ([mem.read32 (exprAddr e + off)], globals, mem) := by
  unfold byteExecRaw
  rw [hdec]
  dsimp only
  rw [eval_exprFieldGetter env fuel hfuel e basePlusOff off hbase he hoff globals mem hmem]

theorem chk_expr_tag_spec (env : ModuleEnv) (e : UInt32) (he : e.toNat < exprMaxEntries)
    (globals : Nat → UInt32) (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 10 rawBody_chk_expr_tag [e] globals mem =
      some ([mem.read32 (exprAddr e)], globals, mem) := by
  simpa using byteExecRaw_exprFieldGetter env 10 (Nat.le_refl _) rawBody_chk_expr_tag 0x06800000 0 rfl
    decode_chk_expr_tag e he (by decide) globals mem hmem

theorem chk_expr_a_spec (env : ModuleEnv) (e : UInt32) (he : e.toNat < exprMaxEntries)
    (globals : Nat → UInt32) (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 10 rawBody_chk_expr_a [e] globals mem =
      some ([mem.read32 (exprAddr e + 4)], globals, mem) :=
  byteExecRaw_exprFieldGetter env 10 (Nat.le_refl _) rawBody_chk_expr_a 0x06800004 4 rfl
    decode_chk_expr_a e he (by decide) globals mem hmem

theorem chk_expr_b_spec (env : ModuleEnv) (e : UInt32) (he : e.toNat < exprMaxEntries)
    (globals : Nat → UInt32) (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 10 rawBody_chk_expr_b [e] globals mem =
      some ([mem.read32 (exprAddr e + 8)], globals, mem) :=
  byteExecRaw_exprFieldGetter env 10 (Nat.le_refl _) rawBody_chk_expr_b 0x06800008 8 rfl
    decode_chk_expr_b e he (by decide) globals mem hmem

theorem chk_expr_c_spec (env : ModuleEnv) (e : UInt32) (he : e.toNat < exprMaxEntries)
    (globals : Nat → UInt32) (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 10 rawBody_chk_expr_c [e] globals mem =
      some ([mem.read32 (exprAddr e + 12)], globals, mem) :=
  byteExecRaw_exprFieldGetter env 10 (Nat.le_refl _) rawBody_chk_expr_c 0x0680000C 12 rfl
    decode_chk_expr_c e he (by decide) globals mem hmem

theorem chk_expr_d_spec (env : ModuleEnv) (e : UInt32) (he : e.toNat < exprMaxEntries)
    (globals : Nat → UInt32) (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 10 rawBody_chk_expr_d [e] globals mem =
      some ([mem.read32 (exprAddr e + 16)], globals, mem) :=
  byteExecRaw_exprFieldGetter env 10 (Nat.le_refl _) rawBody_chk_expr_d 0x06800010 16 rfl
    decode_chk_expr_d e he (by decide) globals mem hmem

theorem chk_expr_loose_bvar_spec (env : ModuleEnv) (e : UInt32) (he : e.toNat < exprMaxEntries)
    (globals : Nat → UInt32) (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 10 rawBody_chk_expr_loose_bvar [e] globals mem =
      some ([mem.read32 (exprAddr e + 24)], globals, mem) :=
  byteExecRaw_exprFieldGetter env 10 (Nat.le_refl _) rawBody_chk_expr_loose_bvar 0x06800018 24 rfl
    decode_chk_expr_loose_bvar e he (by decide) globals mem hmem

theorem chk_expr_flags_spec (env : ModuleEnv) (e : UInt32) (he : e.toNat < exprMaxEntries)
    (globals : Nat → UInt32) (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 10 rawBody_chk_expr_flags [e] globals mem =
      some ([mem.read32 (exprAddr e + 28)], globals, mem) :=
  byteExecRaw_exprFieldGetter env 10 (Nat.le_refl _) rawBody_chk_expr_flags 0x0680001C 28 rfl
    decode_chk_expr_flags e he (by decide) globals mem hmem

theorem r2_expr_tag_spec (env : ModuleEnv) (e : UInt32) (he : e.toNat < exprMaxEntries)
    (globals : Nat → UInt32) (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 10 rawBody_r2_expr_tag [e] globals mem =
      some ([mem.read32 (exprAddr e)], globals, mem) := by
  simpa using byteExecRaw_exprFieldGetter env 10 (Nat.le_refl _) rawBody_r2_expr_tag 0x06800000 0 rfl
    decode_r2_expr_tag e he (by decide) globals mem hmem

theorem r2_expr_a_spec (env : ModuleEnv) (e : UInt32) (he : e.toNat < exprMaxEntries)
    (globals : Nat → UInt32) (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 10 rawBody_r2_expr_a [e] globals mem =
      some ([mem.read32 (exprAddr e + 4)], globals, mem) :=
  byteExecRaw_exprFieldGetter env 10 (Nat.le_refl _) rawBody_r2_expr_a 0x06800004 4 rfl
    decode_r2_expr_a e he (by decide) globals mem hmem

theorem r2_expr_b_spec (env : ModuleEnv) (e : UInt32) (he : e.toNat < exprMaxEntries)
    (globals : Nat → UInt32) (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 10 rawBody_r2_expr_b [e] globals mem =
      some ([mem.read32 (exprAddr e + 8)], globals, mem) :=
  byteExecRaw_exprFieldGetter env 10 (Nat.le_refl _) rawBody_r2_expr_b 0x06800008 8 rfl
    decode_r2_expr_b e he (by decide) globals mem hmem

theorem r2_expr_c_spec (env : ModuleEnv) (e : UInt32) (he : e.toNat < exprMaxEntries)
    (globals : Nat → UInt32) (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 10 rawBody_r2_expr_c [e] globals mem =
      some ([mem.read32 (exprAddr e + 12)], globals, mem) :=
  byteExecRaw_exprFieldGetter env 10 (Nat.le_refl _) rawBody_r2_expr_c 0x0680000C 12 rfl
    decode_r2_expr_c e he (by decide) globals mem hmem

theorem r2_expr_d_spec (env : ModuleEnv) (e : UInt32) (he : e.toNat < exprMaxEntries)
    (globals : Nat → UInt32) (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 10 rawBody_r2_expr_d [e] globals mem =
      some ([mem.read32 (exprAddr e + 16)], globals, mem) :=
  byteExecRaw_exprFieldGetter env 10 (Nat.le_refl _) rawBody_r2_expr_d 0x06800010 16 rfl
    decode_r2_expr_d e he (by decide) globals mem hmem

theorem r2_expr_lbr_spec (env : ModuleEnv) (e : UInt32) (he : e.toNat < exprMaxEntries)
    (globals : Nat → UInt32) (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 10 rawBody_r2_expr_lbr [e] globals mem =
      some ([mem.read32 (exprAddr e + 24)], globals, mem) :=
  byteExecRaw_exprFieldGetter env 10 (Nat.le_refl _) rawBody_r2_expr_lbr 0x06800018 24 rfl
    decode_r2_expr_lbr e he (by decide) globals mem hmem

theorem r2_expr_flags_spec (env : ModuleEnv) (e : UInt32) (he : e.toNat < exprMaxEntries)
    (globals : Nat → UInt32) (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 10 rawBody_r2_expr_flags [e] globals mem =
      some ([mem.read32 (exprAddr e + 28)], globals, mem) :=
  byteExecRaw_exprFieldGetter env 10 (Nat.le_refl _) rawBody_r2_expr_flags 0x0680001C 28 rfl
    decode_r2_expr_flags e he (by decide) globals mem hmem

/-- Semantic soundness of `$chk_expr_tag` & `$r2_expr_tag` against `ExprArena`. -/
theorem expr_tag_correct {mem : ByteMem} (A : ExprArena mem) (env : ModuleEnv)
    (e : UInt32) (hv : A.valid e) (globals : Nat → UInt32)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 10 rawBody_chk_expr_tag [e] globals mem = some ([(A.denote e).tag], globals, mem) ∧
    byteExecRaw env 10 rawBody_r2_expr_tag [e] globals mem = some ([(A.denote e).tag], globals, mem) := by
  have he := A.valid_bound e hv
  have ht := A.tag_eq e hv
  exact ⟨by rw [chk_expr_tag_spec env e he globals mem hmem, ht],
         by rw [r2_expr_tag_spec env e he globals mem hmem, ht]⟩

/-- Semantic soundness of `$chk_expr_loose_bvar` & `$r2_expr_lbr` against `ExprArena`. -/
theorem expr_lbr_correct {mem : ByteMem} (A : ExprArena mem) (env : ModuleEnv)
    (e : UInt32) (hv : A.valid e) (globals : Nat → UInt32)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    ∃ r,
      byteExecRaw env 10 rawBody_chk_expr_loose_bvar [e] globals mem = some ([r], globals, mem) ∧
      byteExecRaw env 10 rawBody_r2_expr_lbr [e] globals mem = some ([r], globals, mem) ∧
      r.toNat = (A.denote e).looseBVarRange := by
  have he := A.valid_bound e hv
  exact ⟨mem.read32 (exprAddr e + 24),
    chk_expr_loose_bvar_spec env e he globals mem hmem,
    r2_expr_lbr_spec env e he globals mem hmem,
    A.lbr_sound e hv⟩

/-- Semantic soundness of `$chk_expr_flags` & `$r2_expr_flags` against `ExprArena`. -/
theorem expr_flags_hasFVar_correct {mem : ByteMem} (A : ExprArena mem) (env : ModuleEnv)
    (e : UInt32) (hv : A.valid e) (globals : Nat → UInt32)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    ∃ f,
      byteExecRaw env 10 rawBody_chk_expr_flags [e] globals mem = some ([f], globals, mem) ∧
      byteExecRaw env 10 rawBody_r2_expr_flags [e] globals mem = some ([f], globals, mem) ∧
      ((f &&& 1) != 0) = (A.denote e).containsFVar := by
  have he := A.valid_bound e hv
  exact ⟨mem.read32 (exprAddr e + 28),
    chk_expr_flags_spec env e he globals mem hmem,
    r2_expr_flags_spec env e he globals mem hmem,
    A.hasFVar_sound e hv⟩

-- =============================================================================
-- 6. Exact Soundness, Completeness & Memory Safety of `$chk_is_closed`
-- =============================================================================

private theorem eval_set_error_exprCoreEnv
    (fuel : Nat) (hfuel : 20 ≤ fuel) (code a b : UInt32) (globals : Nat → UInt32) (mem : ByteMem)
    (hmem : 12 ≤ mem.sizeBytes) :
    byteEvalInstrs exprCoreEnv fuel
      [ .i32Const 0, .i32Load 2 0, .i32Eqz,
        .localGet 0, .i32Eqz, .i32Or,
        .ifElse .empty [
          .i32Const 0, .localGet 0, .i32Store 2 0,
          .i32Const 4, .localGet 1, .i32Store 2 0,
          .i32Const 8, .localGet 2, .i32Store 2 0
        ] [] ]
      { locals := initLocals [code, a, b], globals := globals, mem := mem, stack := [] } =
    .ok .normal {
      locals := initLocals [code, a, b]
      globals := globals
      mem := setErrorMem code a b mem
      stack := []
    } := by
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 20 := ⟨fuel - 20, by omega⟩
  have hload0 : mem.load32 0 = some (mem.read32 0) :=
    mem_load32_of_le mem 0 (by simp; omega)
  have heff0 : effectiveAddr 0 0 = some 0 := by decide
  have heff4 : effectiveAddr 4 0 = some 4 := by decide
  have heff8 : effectiveAddr 8 0 = some 8 := by decide
  simp only [byteEvalInstrs, byteEvalInstr, heff0, hload0, initLocals, List.getD,
    List.getElem?_cons_zero, Option.getD_some]
  unfold setErrorMem
  by_cases hcond : ((boolToU32 (mem.read32 0 == 0) ||| boolToU32 (code == 0)) != 0) = true
  · simp only [hcond, ↓reduceIte, byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
      List.getElem?_cons_zero, Option.getD_some, heff0, heff4, heff8]
    rw [mem_store32_of_le mem 0 code (by simp; omega)]
    simp only [initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [mem_store32_of_le _ 4 a (by simp [Kernel.write32]; omega)]
    simp only [initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [mem_store32_of_le _ 8 b (by simp [Kernel.write32]; omega)]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, byteEvalInstrs]

private theorem exprCoreEnv_set_error :
    exprCoreEnv Generated.FuncId.set_error = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
  rfl

private theorem exprCoreEnv_chk_expr_loose_bvar :
    exprCoreEnv ExprSubst.FuncId.chk_expr_loose_bvar = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_loose_bvar } := by
  rfl

private theorem exprCoreEnv_chk_expr_flags :
    exprCoreEnv ExprSubst.FuncId.chk_expr_flags = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_flags } := by
  rfl

/-- `$chk_is_closed(0)` rejects NULL with error code 12 and returns `[0]`. -/
theorem chk_is_closed_zero (globals : Nat → UInt32) (mem : ByteMem) (hmem : 12 ≤ mem.sizeBytes) :
    byteExecRaw exprCoreEnv 50 rawBody_chk_is_closed [0] globals mem =
      some ([0], globals, setErrorMem 12 0 0 mem) := by
  have h1ne0 : ((1 : UInt32) != 0) = true := by decide
  unfold byteExecRaw
  rw [decode_chk_is_closed]
  simp only [chkIsClosedInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
    List.getElem?_cons_zero, Option.getD_some, beq_self_eq_true, boolToU32, ↓reduceIte,
    h1ne0, exprCoreEnv_set_error, popArgs, List.nil_append, List.cons_append]
  rw [decode_set_error]
  dsimp only
  rw [eval_set_error_exprCoreEnv _ (by omega) 12 0 0 globals mem hmem]
  simp only [takeResults, List.nil_append]

/--
  Flagship Theorem (`chk_is_closed_closed`):
  On any valid closed `MathExpr` (`lbr = 0 ∧ containsFVar = false`), real compiled Wasm32
  `$chk_is_closed(e)` returns `[1]` with ZERO memory writes and ZERO global mutations!
-/
theorem chk_is_closed_of_closed {mem : ByteMem} (A : ExprArena mem)
    (e : UInt32) (hv : A.valid e) (hclosed : (A.denote e).isClosed)
    (globals : Nat → UInt32) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw exprCoreEnv 50 rawBody_chk_is_closed [e] globals mem =
      some ([1], globals, mem) := by
  have hne0 : e ≠ 0 := A.valid_ne_zero e hv
  have he : e.toNat < exprMaxEntries := A.valid_bound e hv
  have hlbr0 : mem.read32 (exprAddr e + 24) = 0 := (A.lbr_eq_zero_iff e hv).mpr hclosed.1
  have hfvar0 : (mem.read32 (exprAddr e + 28) &&& 1) = 0 := (A.hasFVar_eq_zero_iff e hv).mpr hclosed.2
  have hbeq0 : (e == 0) = false := beq_false_of_ne hne0
  have hcond0 : (boolToU32 false != 0) = false := rfl
  have hlbr_bne : (mem.read32 (exprAddr e + 24) != 0) = false := by rw [hlbr0]; rfl
  have hfvar_bne : ((mem.read32 (exprAddr e + 28) &&& 1) != 0) = false := by rw [hfvar0]; rfl
  unfold byteExecRaw
  rw [decode_chk_is_closed]
  simp only [chkIsClosedInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
    List.getElem?_cons_zero, Option.getD_some, hbeq0, hcond0, Bool.false_eq_true, ↓reduceIte,
    exprCoreEnv_chk_expr_loose_bvar, popArgs, List.nil_append]
  rw [decode_chk_expr_loose_bvar]
  dsimp only
  rw [eval_exprFieldGetter exprCoreEnv _ (by omega) e 0x06800018 24 rfl he (by decide) globals mem hmem]
  simp only [takeResults, List.cons_append, List.nil_append, byteEvalInstrs,
    hlbr_bne, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD,
    List.getElem?_cons_zero, Option.getD_some,
    exprCoreEnv_chk_expr_flags, popArgs]
  rw [decode_chk_expr_flags]
  dsimp only
  rw [eval_exprFieldGetter exprCoreEnv _ (by omega) e 0x0680001C 28 rfl he (by decide) globals mem hmem]
  simp only [takeResults, List.cons_append, List.nil_append, byteEvalInstrs,
    hfvar_bne, Bool.false_eq_true, ↓reduceIte]

/--
  Flagship Theorem (`chk_is_closed_open_bvar`):
  If `lbr(e) > 0`, real compiled Wasm32 `$chk_is_closed(e)` sets error code 7 and returns `[0]`.
-/
theorem chk_is_closed_of_loose_bvar {mem : ByteMem} (A : ExprArena mem)
    (e : UInt32) (hv : A.valid e) (hopen : 0 < (A.denote e).looseBVarRange)
    (globals : Nat → UInt32) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw exprCoreEnv 50 rawBody_chk_is_closed [e] globals mem =
      some ([0], globals, setErrorMem 7 e (mem.read32 (exprAddr e + 24)) mem) := by
  have hne0 : e ≠ 0 := A.valid_ne_zero e hv
  have he : e.toNat < exprMaxEntries := A.valid_bound e hv
  have hlbr_ne : mem.read32 (exprAddr e + 24) ≠ 0 := fun hz => by
    have := (A.lbr_eq_zero_iff e hv).mp hz; omega
  have hbeq0 : (e == 0) = false := beq_false_of_ne hne0
  have hcond0 : (boolToU32 false != 0) = false := rfl
  have hlbr_bne : (mem.read32 (exprAddr e + 24) != 0) = true := bne_iff_ne.mpr hlbr_ne
  have hmem12 : 12 ≤ mem.sizeBytes := by unfold Kernel.memSizeBytes at hmem; omega
  unfold byteExecRaw
  rw [decode_chk_is_closed]
  simp only [chkIsClosedInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
    List.getElem?_cons_zero, Option.getD_some, hbeq0, hcond0, Bool.false_eq_true, ↓reduceIte,
    exprCoreEnv_chk_expr_loose_bvar, popArgs, List.nil_append]
  rw [decode_chk_expr_loose_bvar]
  dsimp only
  rw [eval_exprFieldGetter exprCoreEnv _ (by omega) e 0x06800018 24 rfl he (by decide) globals mem hmem]
  simp only [takeResults, List.cons_append, List.nil_append, byteEvalInstrs, byteEvalInstr,
    hlbr_bne, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some,
    exprCoreEnv_chk_expr_loose_bvar, popArgs]
  rw [decode_chk_expr_loose_bvar]
  dsimp only
  rw [eval_exprFieldGetter exprCoreEnv _ (by omega) e 0x06800018 24 rfl he (by decide) globals mem hmem]
  simp only [takeResults, List.cons_append, List.nil_append,
    exprCoreEnv_set_error, popArgs]
  rw [decode_set_error]
  dsimp only
  rw [eval_set_error_exprCoreEnv _ (by omega) 7 e (mem.read32 (exprAddr e + 24)) globals mem hmem12]

/--
  Flagship Theorem (`chk_is_closed_has_fvar`):
  If `lbr(e) = 0` and `containsFVar(e) = true`, real compiled Wasm32 `$chk_is_closed(e)`
  sets error code 7 and returns `[0]`.
-/
theorem chk_is_closed_of_has_fvar {mem : ByteMem} (A : ExprArena mem)
    (e : UInt32) (hv : A.valid e)
    (hlbr : (A.denote e).looseBVarRange = 0) (hfvar : (A.denote e).containsFVar = true)
    (globals : Nat → UInt32) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw exprCoreEnv 50 rawBody_chk_is_closed [e] globals mem =
      some ([0], globals, setErrorMem 7 e 1 mem) := by
  have hne0 : e ≠ 0 := A.valid_ne_zero e hv
  have he : e.toNat < exprMaxEntries := A.valid_bound e hv
  have hlbr0 : mem.read32 (exprAddr e + 24) = 0 := (A.lbr_eq_zero_iff e hv).mpr hlbr
  have hfvar_bne : ((mem.read32 (exprAddr e + 28) &&& 1) != 0) = true := by
    rw [A.hasFVar_sound e hv, hfvar]
  have hbeq0 : (e == 0) = false := beq_false_of_ne hne0
  have hcond0 : (boolToU32 false != 0) = false := rfl
  have hlbr_bne : (mem.read32 (exprAddr e + 24) != 0) = false := by rw [hlbr0]; rfl
  have hmem12 : 12 ≤ mem.sizeBytes := by unfold Kernel.memSizeBytes at hmem; omega
  unfold byteExecRaw
  rw [decode_chk_is_closed]
  simp only [chkIsClosedInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
    List.getElem?_cons_zero, Option.getD_some, hbeq0, hcond0, Bool.false_eq_true, ↓reduceIte,
    exprCoreEnv_chk_expr_loose_bvar, popArgs, List.nil_append]
  rw [decode_chk_expr_loose_bvar]
  dsimp only
  rw [eval_exprFieldGetter exprCoreEnv _ (by omega) e 0x06800018 24 rfl he (by decide) globals mem hmem]
  simp only [takeResults, List.cons_append, List.nil_append, byteEvalInstrs,
    hlbr_bne, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD,
    List.getElem?_cons_zero, Option.getD_some,
    exprCoreEnv_chk_expr_flags, popArgs]
  rw [decode_chk_expr_flags]
  dsimp only
  rw [eval_exprFieldGetter exprCoreEnv _ (by omega) e 0x0680001C 28 rfl he (by decide) globals mem hmem]
  simp only [takeResults, List.cons_append, List.nil_append, byteEvalInstrs, byteEvalInstr,
    hfvar_bne, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some,
    exprCoreEnv_set_error, popArgs]
  rw [decode_set_error]
  dsimp only
  rw [eval_set_error_exprCoreEnv _ (by omega) 7 e 1 globals mem hmem12]

/--
  Flagship Completeness & Soundness Theorem (`chk_is_closed_iff`):
  On any valid `e` in `ExprArena`, real compiled Wasm32 `$chk_is_closed(e)` returns `[1]`
  iff `(A.denote e).isClosed` (i.e. `looseBVarRange = 0 ∧ containsFVar = false`),
  and in that case performs ZERO memory writes!
-/
theorem chk_is_closed_sound_and_complete {mem : ByteMem} (A : ExprArena mem)
    (e : UInt32) (hv : A.valid e) (globals : Nat → UInt32)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    (∃ mem', byteExecRaw exprCoreEnv 50 rawBody_chk_is_closed [e] globals mem = some ([1], globals, mem')) ↔
      (A.denote e).isClosed := by
  constructor
  · rintro ⟨mem', hrun⟩
    by_cases hlbr : (A.denote e).looseBVarRange = 0
    · cases hfvar : (A.denote e).containsFVar with
      | false => exact ⟨hlbr, hfvar⟩
      | true =>
        rw [chk_is_closed_of_has_fvar A e hv hlbr hfvar globals hmem] at hrun
        injection hrun with h; injection h with hs
        exact absurd hs (by decide)
    · have hpos : 0 < (A.denote e).looseBVarRange := Nat.pos_of_ne_zero hlbr
      rw [chk_is_closed_of_loose_bvar A e hv hpos globals hmem] at hrun
      injection hrun with h; injection h with hs
      exact absurd hs (by decide)
  · intro hclosed
    exact ⟨mem, chk_is_closed_of_closed A e hv hclosed globals hmem⟩

end Proofs.ExprCore
