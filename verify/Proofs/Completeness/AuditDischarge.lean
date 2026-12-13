import Proofs.Completeness.DeclStep
import Proofs.KernelWitness.WitnessAsts
import Generated.AllKernelBytes

/-!
  `Proofs.Completeness.AuditDischarge` — Wave 24 Critical Audit & Partial Bytecode
  Discharge of `Proofs.Completeness.TypingCompletenessContracts`.

  **Audit Summary for `OBLIGATIONS.md` (`C1` MUST REMAIN `OPEN`)**:
  `TypingCompletenessContracts envM` has 4 fields:
  1. `declAllocSpec` — **DISCHARGED** below on both `Generated.All.allKernelEnv` and
     `Proofs.VerticalCore.verticalEnv` (purely syntactic bytecode lock).
  2. `ensureSortComplete` — **PARTIALLY DISCHARGED** below directly from real Wasm32
     bytecode (`ensureSortInstrs` → `whnfInstrs` → 2,798-byte `rawBody_whnf_eval` +
     `chk_expr_tag` + `chk_expr_a`) for any expression already denoting `.sort u` with
     `lvl < 2^31` (works on both `allKernelEnv` and `verticalEnv`!).
     **REMAINING OPEN**: non-syntactic `ty` that is only definitionally equal to `.sort u`
     and requires full `$whnf` termination + completeness.
  3. `inferTypeComplete` — **OPEN** (and structurally over-constrained: requires
     `st'.globals = g` and `S1.f3.arena.exprValid = S.f3.arena.exprValid`, which is
     violated by real arena-allocating `$infer_type` calls such as `ForallE`, `Lam`,
     `App`, `LetE`, and cache-miss `Sort u`; see `AddDeclExec.lean` where `polyIdAx`
     allocates `g 2: 2→3, g 3: 6→9`).
  4. `verifyPairComplete` — **OPEN** (depends on total-correctness completeness of
     `$chk_infer_sort`, `$chk_check_type`, `$infer_type`, `$is_def_eq_types`, `$whnf`,
     and likewise requires the over-constrained `st'.globals = g`).

  Therefore `C1` (`Completeness v1`) **MUST remain `OPEN`** until the remaining
  semantic completeness obligations (and the `st'.globals = g` framing over-constraint)
  are resolved.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc

-- =============================================================================
-- 1. Field 1 (`declAllocSpec`): Discharged on `allKernelEnv` & `verticalEnv`
-- =============================================================================

set_option maxRecDepth 8192 in
/-- `TypingCompletenessContracts.declAllocSpec` holds on real `Generated.All.allKernelEnv`. -/
theorem declAllocSpec_allKernelEnv :
    allKernelEnv FuncId.chk_decl_alloc =
      some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc } := rfl

/-- `TypingCompletenessContracts.declAllocSpec` holds on `verticalEnv`. -/
theorem declAllocSpec_verticalEnv :
    verticalEnv FuncId.chk_decl_alloc =
      some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc } := rfl

-- =============================================================================
-- 2. Field 2 (`ensureSortComplete`): Fast-Path Discharged Directly from Bytecode
-- =============================================================================

private theorem chk_expr_field_triple {envM : ModuleEnv} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx) {e : UInt32}
    (heV : A.exprValid e) {base off : UInt32}
    (hbase : (base = 0x06800000 ∧ off = 0) ∨ (base = 0x06800004 ∧ off = 4)) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      (exprFieldInstrs base)
      (FuncPost (fun st' => st'.stack = [m.read32 (exprAddr e + off)] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl
  have hlt := A.expr_valid_lt e heV
  have hea := exprAddr_toNat e hlt
  have haddrEq : base + (e <<< ((5 : UInt32) &&& 31)) = exprAddr e + off := by
    rcases hbase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [exprAddr]
    · unfold exprAddr
      change (0x06800000 + 4 : UInt32) + (e <<< 5) = (0x06800000 : UInt32) + (e <<< 5) + 4
      rw [UInt32.add_assoc, UInt32.add_comm (4 : UInt32), ← UInt32.add_assoc]
  have hoffN : off.toNat ≤ 4 := by rcases hbase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have haddN : (exprAddr e + off).toNat = (exprAddr e).toNat + off.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by unfold exprMaxEntries at hlt; omega)]
  have hsum : (exprAddr e + off).toNat + 4 ≤ m.sizeBytes := by
    have hsz := A.mem_size; unfold Kernel.memSizeBytes at hsz; unfold exprMaxEntries at hlt; omega
  have heff : effectiveAddr (exprAddr e + off) 0 = some (exprAddr e + off) := by
    unfold effectiveAddr; simp [show (0 : UInt32).toNat = 0 from rfl]; exact Nat.mod_lt _ (by decide)
  unfold exprFieldInstrs
  apply wp_i32Const; apply wp_localGet; wasm_norm
  apply wp_i32Const; apply wp_i32Shl; wasm_norm
  apply wp_i32Add; wasm_norm
  rw [haddrEq]
  apply wp_i32Load heff hsum
  apply wp_nil
  exact ⟨Or.inl rfl, rfl, rfl, rfl⟩

/--
  **Bytecode Discharge of `ensureSortComplete` on Syntactic `Sort u` Expressions**:
  For ANY `envM` carrying real `r2_expr_tag` (123), `whnf_eval` (183), `whnf` (185),
  `chk_expr_tag` (206), and `chk_expr_a` (207), whenever `ty` is valid, denotes `.sort u`,
  and its level ID satisfies `lvl.toNat < 2^31`, real compiled Wasm32 `$ensure_sort`
  (`ensureSortInstrs`) **terminates** with `[lvl]`, `¬(toInt32 lvl < 0)`, `st'.globals = g`,
  and `st'.mem = m` (preserving `CompleteState` identically)!
-/
theorem ensureSortComplete_sort_fast
    {envM : ModuleEnv}
    (h123 : envM 123 = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag })
    (h183 : envM FuncId.whnf_eval = some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval })
    (h185 : envM FuncId.whnf = some { numParams := 1, numResults := 1, rawBytes := rawBody_whnf })
    (h206 : envM FuncId.chk_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag })
    (h207 : envM FuncId.chk_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a })
    {m g env} (S : CompleteState m g env) {ty : UInt32} {u : VLevel}
    (htyV : S.f3.arena.exprValid ty)
    (htySort : S.f3.arena.denoteExpr ty = .sort u)
    (hlvlSigned : (m.read32 (exprAddr ty + 4)).toNat < 2 ^ 31) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [ty], g, m, []⟩)
      ensureSortInstrs
      (FuncPost (fun st' =>
        ∃ lvl : UInt32, st'.stack = [lvl] ∧ ¬(toInt32 lvl < 0) ∧
        st'.globals = g ∧ memAgreeOn m st'.mem 0x2C 0x35000000 ∧
        st'.mem.sizeBytes = m.sizeBytes ∧
        ∃ S1 : CompleteState st'.mem g env,
          S1.f3.arena.exprValid = S.f3.arena.exprValid ∧
          S1.f3.arena.denoteExpr = S.f3.arena.denoteExpr ∧
          S1.f3.arena.lvlValid = S.f3.arena.lvlValid ∧
          S1.f3.arena.denoteLevel = S.f3.arena.denoteLevel)) := by
  rintro _ rfl
  have htyNe0 : ty ≠ 0 := S.f3.arena.expr_valid_ne0 ty htyV
  have htyBeqF : (ty == 0) = false := beq_false_of_ne htyNe0
  have hspec := S.f3.arena.expr_node_spec ty htyV
  rw [htySort] at hspec
  have htag : m.read32 (exprAddr ty + 0) = 2 := by simpa using hspec.1
  have hfast : WhnfFastPath (S.f3.arena.denoteExpr ty) := Or.inr (Or.inl (by rw [htySort]; rfl))
  have hdec183 : Decode.decodeBody rawBody_whnf_eval = some ⟨_, Proofs.KernelWitness.ast_183⟩ :=
    Proofs.KernelWitness.dec_183
  have hwhnfTr : WasmTriple envM
      (fun st => st = ⟨initLocals [ty], g, m, []⟩)
      whnfInstrs
      (FuncPost (fun st' => st'.stack = [ty] ∧ st'.globals = g ∧ st'.mem = m)) := by
    rintro _ rfl
    unfold whnfInstrs
    apply wp_localGet; wasm_norm
    apply wp_i32Const
    wasm_call h183 hdec183 (whnf_eval_fast_triple (allowDelta := 1) h123 S.f3.arena htyV hfast hdec183)
    · rfl
    · rintro st1 ⟨hstk1, hg1, hm1⟩
      rw [hstk1, hg1, hm1]; refine ⟨[ty], rfl, ?_⟩
      apply wp_nil; exact ⟨Or.inl rfl, rfl, rfl, rfl⟩
  unfold ensureSortInstrs
  apply wp_localGet; wasm_norm
  apply wp_i32Eqz; wasm_norm
  apply wp_ifElse
  · intro h; simp [boolToU32, htyBeqF] at h
  · intro _
    apply wp_nil; dsimp only
    apply wp_localGet; wasm_norm
    wasm_call h185 decode_whnf hwhnfTr
    · rfl
    · rintro st1 ⟨hstk1, hg1, hm1⟩
      rw [hstk1, hg1, hm1]; refine ⟨[ty], rfl, ?_⟩
      apply wp_localSet
      apply wp_localGet; wasm_norm
      apply wp_i32Eqz; wasm_norm
      apply wp_ifElse
      · intro h; simp [boolToU32, htyBeqF] at h
      · intro _
        apply wp_nil; dsimp only
        apply wp_localGet; wasm_norm
        wasm_call h206 decode_chk_expr_tag (chk_expr_field_triple S.f3.arena htyV (Or.inl ⟨rfl, rfl⟩))
        · rfl
        · rintro st2 ⟨hstk2, hg2, hm2⟩
          rw [hstk2, hg2, hm2, htag]; refine ⟨[2], rfl, ?_⟩
          apply wp_i32Const; apply wp_i32Eq; wasm_norm
          apply wp_ifElse
          · intro _
            apply wp_localGet; wasm_norm
            wasm_call h207 decode_chk_expr_a (chk_expr_field_triple S.f3.arena htyV (Or.inr ⟨rfl, rfl⟩))
            · rfl
            · rintro st3 ⟨hstk3, hg3, hm3⟩
              rw [hstk3, hg3, hm3]; refine ⟨[m.read32 (exprAddr ty + 4)], rfl, ?_⟩
              apply wp_ret
              have hnonneg : ¬(toInt32 (m.read32 (exprAddr ty + 4)) < 0) := by
                unfold toInt32
                split <;> omega
              exact ⟨Or.inr rfl, m.read32 (exprAddr ty + 4), rfl, hnonneg, rfl,
                fun _ _ _ => rfl, rfl, S, rfl, rfl, rfl, rfl⟩
          · intro h; cases h

set_option maxRecDepth 8192 in
/-- Direct instantiation of `ensureSortComplete_sort_fast` on real `Generated.All.allKernelEnv`. -/
theorem ensureSortComplete_sort_fast_allKernelEnv
    {m g env} (S : CompleteState m g env) {ty : UInt32} {u : VLevel}
    (htyV : S.f3.arena.exprValid ty)
    (htySort : S.f3.arena.denoteExpr ty = .sort u)
    (hlvlSigned : (m.read32 (exprAddr ty + 4)).toNat < 2 ^ 31) :
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [ty], g, m, []⟩)
      ensureSortInstrs
      (FuncPost (fun st' =>
        ∃ lvl : UInt32, st'.stack = [lvl] ∧ ¬(toInt32 lvl < 0) ∧
        st'.globals = g ∧ memAgreeOn m st'.mem 0x2C 0x35000000 ∧
        st'.mem.sizeBytes = m.sizeBytes ∧
        ∃ S1 : CompleteState st'.mem g env,
          S1.f3.arena.exprValid = S.f3.arena.exprValid ∧
          S1.f3.arena.denoteExpr = S.f3.arena.denoteExpr ∧
          S1.f3.arena.lvlValid = S.f3.arena.lvlValid ∧
          S1.f3.arena.denoteLevel = S.f3.arena.denoteLevel)) :=
  ensureSortComplete_sort_fast rfl rfl rfl rfl rfl S htyV htySort hlvlSigned

end Proofs.Completeness
