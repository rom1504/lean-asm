import Kernel

/-!
  `Proofs.LevelZero` — Mathematical correctness of the actual compiled
  `$level_is_zero`, `$hash_mix`, and `$u32_max` Wasm32 bytecodes from
  `build/lean_kernel_wasi.wasm`.
-/

namespace Proofs.LevelZero

open Wasm Kernel Generated

-- =============================================================================
-- 1. `$level_is_zero` against a clean mathematical `MathLevel` specification
-- =============================================================================

/-- Mathematical universe level syntax (matching Lean 4's `Level`). -/
inductive MathLevel where
  | zero
  | succ (l : MathLevel)
  | max (l1 l2 : MathLevel)
  | imax (l1 l2 : MathLevel)
  | param (nameId : Nat)
  deriving Repr, DecidableEq

/-- Mathematical predicate: is `l` syntactically `Level.zero`? -/
def MathLevel.isZero : MathLevel → Bool
  | .zero => true
  | _ => false

/--
  Abstraction relation for the kernel's hash-consed Level Arena (`wat/00_header.wat`
  line 12: `0 = Level.zero`, all other levels allocated with `LevelId ≥ 1`).
-/
structure LevelStore where
  denote : UInt32 → MathLevel
  zero_iff : ∀ id : UInt32, denote id = .zero ↔ id = 0

/-- Exact decoded AST of `$level_is_zero` from `rawBody_level_is_zero` (proved by `rfl`). -/
theorem decode_level_is_zero :
    Decode.decodeBody rawBody_level_is_zero = some {
      numLocals := 0
      instrs := [.localGet 0, .i32Eqz]
    } := by rfl

/-- Exact operational specification of `$level_is_zero` bytecode. -/
theorem level_is_zero_spec (l : UInt32) (globals : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw kernelEnv 20 rawBody_level_is_zero [l] globals mem =
      some ([boolToU32 (l == 0)], globals, mem) := by
  unfold byteExecRaw
  rw [decode_level_is_zero]
  simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
    List.getElem?_cons_zero, Option.getD_some]

/--
  Mathematical correctness of `$level_is_zero`:
  Under any valid `LevelStore`, executing the actual `$level_is_zero` Wasm32
  bytecode returns `1` iff the represented `MathLevel` is `MathLevel.zero`,
  and `0` otherwise, with zero state mutation.
-/
theorem level_is_zero_correct
    (S : LevelStore) (l : UInt32) (globals : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw kernelEnv 20 rawBody_level_is_zero [l] globals mem =
      some ([boolToU32 (S.denote l).isZero], globals, mem) := by
  rw [level_is_zero_spec]
  congr 2
  congr 1
  congr 1
  cases hl : S.denote l with
  | zero =>
    have h0 : l = 0 := (S.zero_iff l).mp hl
    simp [h0, MathLevel.isZero]
  | succ _ =>
    have hne : l ≠ 0 := fun h => by have := (S.zero_iff l).mpr h; rw [hl] at this; cases this
    simp [hne, MathLevel.isZero]
  | max _ _ =>
    have hne : l ≠ 0 := fun h => by have := (S.zero_iff l).mpr h; rw [hl] at this; cases this
    simp [hne, MathLevel.isZero]
  | imax _ _ =>
    have hne : l ≠ 0 := fun h => by have := (S.zero_iff l).mpr h; rw [hl] at this; cases this
    simp [hne, MathLevel.isZero]
  | param _ =>
    have hne : l ≠ 0 := fun h => by have := (S.zero_iff l).mpr h; rw [hl] at this; cases this
    simp [hne, MathLevel.isZero]

-- =============================================================================
-- 2. `$hash_mix` totality, purity, determinism, and exact formula
-- =============================================================================

/-- Exact decoded AST of `$hash_mix` from `rawBody_hash_mix` (proved by `rfl`). -/
theorem decode_hash_mix :
    Decode.decodeBody rawBody_hash_mix = some {
      numLocals := 1
      instrs := [
        .localGet 0, .localGet 1, .i32Const 0x9E3779B1, .i32Mul, .i32Xor, .localSet 2,
        .localGet 2, .localGet 2, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 0x85EBCA6B, .i32Mul, .localSet 2,
        .localGet 2, .localGet 2, .i32Const 13, .i32ShrU, .i32Xor
      ]
    } := by rfl

/-- Pure mathematical specification of `$hash_mix`. -/
def hashMixSpec (h v : UInt32) : UInt32 :=
  let x1 := h ^^^ (v * 0x9E3779B1)
  let x2 := (x1 ^^^ (x1 >>> (16 &&& 31))) * 0x85EBCA6B
  x2 ^^^ (x2 >>> (13 &&& 31))

/--
  Totality, purity, and exact mathematical correctness of `$hash_mix` bytecode:
  for ALL `h, v, globals, mem`, never traps, leaves `globals` and `mem` untouched,
  and computes `hashMixSpec h v`.
-/
theorem hash_mix_spec (h v : UInt32) (globals : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw kernelEnv 25 rawBody_hash_mix [h, v] globals mem =
      some ([hashMixSpec h v], globals, mem) := by
  unfold byteExecRaw hashMixSpec
  rw [decode_hash_mix]
  rfl

/-- Determinism of `$hash_mix`: result depends ONLY on `(h, v)`, never on globals or memory. -/
theorem hash_mix_deterministic
    (h v : UInt32) (g1 g2 : Nat → UInt32) (m1 m2 : ByteMem) (r1 r2 : UInt32)
    (h1 : byteExecRaw kernelEnv 25 rawBody_hash_mix [h, v] g1 m1 = some ([r1], g1, m1))
    (h2 : byteExecRaw kernelEnv 25 rawBody_hash_mix [h, v] g2 m2 = some ([r2], g2, m2)) :
    r1 = r2 := by
  rw [hash_mix_spec] at h1 h2
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at h1 h2
  rw [← h1, ← h2]

-- =============================================================================
-- 3. `$u32_max` mathematical correctness (commutativity, upper bound)
-- =============================================================================

/-- Exact decoded AST of `$u32_max` from `rawBody_u32_max` (proved by `rfl`). -/
theorem decode_u32_max :
    Decode.decodeBody rawBody_u32_max = some {
      numLocals := 0
      instrs := [.localGet 0, .localGet 1, .localGet 0, .localGet 1, .i32GeU, .select]
    } := by rfl

private theorem boolToU32_ne_zero (b : Bool) : (boolToU32 b != 0) = b := by
  cases b <;> rfl

/-- Exact specification of `$u32_max` bytecode. -/
theorem u32_max_spec (a b : UInt32) (globals : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw kernelEnv 20 rawBody_u32_max [a, b] globals mem =
      some ([if b ≤ a then a else b], globals, mem) := by
  unfold byteExecRaw
  rw [decode_u32_max]
  simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    boolToU32_ne_zero, decide_eq_true_eq]

/-- `$u32_max` returns an upper bound of both arguments (`a ≤ res ∧ b ≤ res`). -/
theorem u32_max_ge_both (a b : UInt32) (globals : Nat → UInt32) (mem : ByteMem) :
    ∃ res,
      byteExecRaw kernelEnv 20 rawBody_u32_max [a, b] globals mem = some ([res], globals, mem) ∧
      a ≤ res ∧ b ≤ res ∧ (res = a ∨ res = b) := by
  rw [u32_max_spec]
  by_cases h : b ≤ a
  · simp only [h, ↓reduceIte]
    exact ⟨a, rfl, UInt32.le_refl a, h, Or.inl rfl⟩
  · simp only [h, ↓reduceIte]
    refine ⟨b, rfl, ?_, UInt32.le_refl b, Or.inr rfl⟩
    have hnotle : ¬(b.toNat ≤ a.toNat) := fun hle => h (UInt32.le_iff_toNat_le.mpr hle)
    exact UInt32.le_iff_toNat_le.mpr (by omega)

end Proofs.LevelZero
