import Kernel

/-!
  `Proofs.CacheEpoch` — Two-epoch cache soundness on the actual compiled
  `$cache_epoch_for` and `$cache_epoch_valid` Wasm32 bytecodes from
  `build/lean_kernel_wasi.wasm`.

  Key security / soundness invariants proved:
  1. Persistent entries (`a < g_decl_mark ∧ b < g_decl_mark`) always receive
     even epoch `g_cache_epoch <<< 1`.
  2. Transient entries (`¬(a < g_decl_mark ∧ b < g_decl_mark)`) always receive
     odd epoch `(g_trans_epoch <<< 1) ||| 1`.
  3. Persistent and transient epochs can NEVER collide (`ep_pers ≠ ep_trans`),
     regardless of epoch counter values.
  4. `$cache_epoch_valid` accepts an epoch iff it equals the current persistent
     or transient epoch; every epoch produced by `$cache_epoch_for` is valid.
-/

namespace Proofs.CacheEpoch

open Wasm Kernel Generated

/-- Exact decoded AST of `$cache_epoch_for` from `rawBody_cache_epoch_for` (proved by `rfl`). -/
theorem decode_cache_epoch_for :
    Decode.decodeBody rawBody_cache_epoch_for = some {
      numLocals := 1
      instrs := [
        .globalGet GlobalId.g_decl_mark, .localSet 2,
        .localGet 0, .localGet 2, .i32LtU,
        .localGet 1, .localGet 2, .i32LtU,
        .i32And,
        .ifElse .empty [
          .globalGet GlobalId.g_cache_epoch, .i32Const 1, .i32Shl, .ret
        ] [],
        .globalGet GlobalId.g_trans_epoch, .i32Const 1, .i32Shl, .i32Const 1, .i32Or
      ]
    } := by rfl

/-- Exact decoded AST of `$cache_epoch_valid` from `rawBody_cache_epoch_valid` (proved by `rfl`). -/
theorem decode_cache_epoch_valid :
    Decode.decodeBody rawBody_cache_epoch_valid = some {
      numLocals := 0
      instrs := [
        .localGet 0,
        .globalGet GlobalId.g_cache_epoch, .i32Const 1, .i32Shl, .i32Eq,
        .localGet 0,
        .globalGet GlobalId.g_trans_epoch, .i32Const 1, .i32Shl, .i32Const 1, .i32Or, .i32Eq,
        .i32Or
      ]
    } := by rfl

/-- Persistent epoch tag: `(g_cache_epoch <<< 1)` (always even). -/
def persistentEpoch (g : Nat → UInt32) : UInt32 :=
  g GlobalId.g_cache_epoch <<< (1 &&& 31)

/-- Transient epoch tag: `((g_trans_epoch <<< 1) ||| 1)` (always odd). -/
def transientEpoch (g : Nat → UInt32) : UInt32 :=
  (g GlobalId.g_trans_epoch <<< (1 &&& 31)) ||| 1

/-- Bit-level parity: every persistent epoch has LSB = 0 (even). -/
theorem persistentEpoch_even (g : Nat → UInt32) :
    (persistentEpoch g &&& 1) = 0 := by
  unfold persistentEpoch
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_shiftLeft]
  have hsh : ((1 : UInt32) &&& 31).toNat % 32 = 1 := by decide
  rw [hsh, Nat.shiftLeft_eq]
  change ((g GlobalId.g_cache_epoch).toNat * 2 ^ 1 % 2 ^ 32 &&& 1) = 0
  rw [Nat.and_one_is_mod]
  omega

/-- Bit-level parity: every transient epoch has LSB = 1 (odd). -/
theorem transientEpoch_odd (g : Nat → UInt32) :
    (transientEpoch g &&& 1) = 1 := by
  unfold transientEpoch
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_shiftLeft]
  have hsh : ((1 : UInt32) &&& 31).toNat % 32 = 1 := by decide
  rw [hsh, Nat.shiftLeft_eq]
  change (((g GlobalId.g_trans_epoch).toNat * 2 ^ 1 % 2 ^ 32 ||| 1) &&& 1) = 1
  rw [Nat.and_one_is_mod, Nat.or_mod_two_eq_one]
  exact Or.inr rfl

/-- Persistent and transient epochs can NEVER collide, for any global states `g1, g2`. -/
theorem persistent_ne_transient (g1 g2 : Nat → UInt32) :
    persistentEpoch g1 ≠ transientEpoch g2 := by
  intro h
  have h1 := persistentEpoch_even g1
  have h2 := transientEpoch_odd g2
  rw [h] at h1
  rw [h2] at h1
  exact absurd h1 (by decide)

private theorem boolToU32_and_ne_zero (p q : Bool) :
    ((boolToU32 p &&& boolToU32 q) != 0) = (p && q) := by
  cases p <;> cases q <;> rfl

private theorem boolToU32_or_eq (p q : Bool) :
    (boolToU32 p ||| boolToU32 q) = boolToU32 (p || q) := by
  cases p <;> cases q <;> rfl

/--
  End-to-end specification of actual `$cache_epoch_for` bytecode:
  returns `persistentEpoch globals` when both `a` and `b` are `< g_decl_mark`,
  and `transientEpoch globals` otherwise; performs zero memory writes and
  leaves globals unchanged.
-/
theorem cache_epoch_for_spec
    (a b : UInt32) (globals : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw kernelEnv 100 rawBody_cache_epoch_for [a, b] globals mem =
      some ([if decide (a < globals GlobalId.g_decl_mark) &&
                decide (b < globals GlobalId.g_decl_mark)
             then persistentEpoch globals
             else transientEpoch globals], globals, mem) := by
  unfold byteExecRaw persistentEpoch transientEpoch
  rw [decode_cache_epoch_for]
  simp only [byteEvalInstrs, byteEvalInstr, setAt, initLocals, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    beq_self_eq_true, show (0 == 2) = false by rfl,
    show (1 == 2) = false by rfl, Bool.false_eq_true, ↓reduceIte,
    boolToU32_and_ne_zero]
  by_cases h : a < globals GlobalId.g_decl_mark ∧ b < globals GlobalId.g_decl_mark
  · simp only [h.1, h.2, decide_true, Bool.and_self, ↓reduceIte, byteEvalInstrs, byteEvalInstr]
  · have hfalse : (decide (a < globals GlobalId.g_decl_mark) &&
                   decide (b < globals GlobalId.g_decl_mark)) = false := by
      cases ha : decide (a < globals GlobalId.g_decl_mark)
      · rfl
      · cases hb : decide (b < globals GlobalId.g_decl_mark)
        · rfl
        · exfalso; exact h ⟨of_decide_eq_true ha, of_decide_eq_true hb⟩
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, byteEvalInstrs]

/--
  Non-collision theorem directly on actual `$cache_epoch_for` Wasm bytecode:
  a persistent entry (`a1 < mark1 ∧ b1 < mark1`) and a transient entry
  (`¬(a2 < mark2 ∧ b2 < mark2)`) can NEVER obtain equal epoch tags.
-/
theorem cache_epoch_no_collision
    (a1 b1 a2 b2 : UInt32) (g1 g2 : Nat → UInt32) (m1 m2 : ByteMem)
    (ep1 ep2 : UInt32)
    (hpers : a1 < g1 GlobalId.g_decl_mark ∧ b1 < g1 GlobalId.g_decl_mark)
    (htrans : ¬(a2 < g2 GlobalId.g_decl_mark ∧ b2 < g2 GlobalId.g_decl_mark))
    (h1 : byteExecRaw kernelEnv 100 rawBody_cache_epoch_for [a1, b1] g1 m1 = some ([ep1], g1, m1))
    (h2 : byteExecRaw kernelEnv 100 rawBody_cache_epoch_for [a2, b2] g2 m2 = some ([ep2], g2, m2)) :
    ep1 ≠ ep2 := by
  rw [cache_epoch_for_spec] at h1 h2
  have hp : (decide (a1 < g1 GlobalId.g_decl_mark) && decide (b1 < g1 GlobalId.g_decl_mark)) = true := by
    simp [hpers.1, hpers.2]
  have ht : (decide (a2 < g2 GlobalId.g_decl_mark) && decide (b2 < g2 GlobalId.g_decl_mark)) = false := by
    cases ha : decide (a2 < g2 GlobalId.g_decl_mark)
    · rfl
    · cases hb : decide (b2 < g2 GlobalId.g_decl_mark)
      · rfl
      · exfalso; exact htrans ⟨of_decide_eq_true ha, of_decide_eq_true hb⟩
  simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at h1
  simp only [ht, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at h2
  rw [← h1, ← h2]
  exact persistent_ne_transient g1 g2

/--
  End-to-end specification of actual `$cache_epoch_valid` bytecode:
  returns `[1]` iff `ep = persistentEpoch globals ∨ ep = transientEpoch globals`,
  and `[0]` otherwise; leaves globals and memory unchanged.
-/
theorem cache_epoch_valid_spec
    (ep : UInt32) (globals : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw kernelEnv 100 rawBody_cache_epoch_valid [ep] globals mem =
      some ([boolToU32 ((ep == persistentEpoch globals) || (ep == transientEpoch globals))],
            globals, mem) := by
  unfold byteExecRaw persistentEpoch transientEpoch
  rw [decode_cache_epoch_valid]
  simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
    List.getElem?_cons_zero, Option.getD_some, boolToU32_or_eq]

/--
  Round-trip soundness: every epoch produced by `$cache_epoch_for` is
  accepted (`[1]`) by `$cache_epoch_valid` in the same global state.
-/
theorem cache_epoch_for_always_valid
    (a b : UInt32) (globals : Nat → UInt32) (mem : ByteMem) :
    ∃ ep,
      byteExecRaw kernelEnv 100 rawBody_cache_epoch_for [a, b] globals mem = some ([ep], globals, mem) ∧
      byteExecRaw kernelEnv 100 rawBody_cache_epoch_valid [ep] globals mem = some ([1], globals, mem) := by
  rw [cache_epoch_for_spec]
  refine ⟨_, rfl, ?_⟩
  rw [cache_epoch_valid_spec]
  cases ha : decide (a < globals GlobalId.g_decl_mark) <;>
  cases hb : decide (b < globals GlobalId.g_decl_mark) <;>
  simp [boolToU32]

end Proofs.CacheEpoch
