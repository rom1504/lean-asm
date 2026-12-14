import Proofs.Completeness.DefEqMultiSpineComplete

/-!
  `Proofs.Completeness.DefEqDeltaHeightTail` — Modular 3-way delta-height unfolding dispatch
  helper (`LHS-only`, `RHS-only`, and `Both-def` height comparison `h1 > h2`, `h2 > h1`, `h1 = h2`)
  for `$r2_is_def_eq_core` (`spec_202`, 1,098 B) on `Generated.All.allKernelEnv`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.WhnfDefEqSound

/-- Single-side unfold + `whnf_core` continuation used by `DeltaHeightBranch`. -/
def UnfoldWhnfStep (u : UInt32) (gK : Nat → UInt32) (mK : ByteMem)
    (P : UInt32 → (Nat → UInt32) → ByteMem → Prop) : Prop :=
  ∃ bU : FuncBody, Decode.decodeBody spec_186.rawBytes = some bU ∧
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [u], gK, mK, []⟩) bU.instrs
      (FuncPost (fun stU => ∃ u' : UInt32, u' ≠ 0 ∧ stU.stack = [u'] ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [u'], stU.globals, stU.mem, []⟩) whnfCoreInstrs
          (FuncPost (fun stW => ∃ u'' : UInt32, stW.stack = [u''] ∧ P u'' stW.globals stW.mem))))

/-- 3-way delta-height unfolding branch contract (`LHS-only`, `RHS-only`, or `Both-def` height comparison). -/
def DeltaHeightBranch (u1 u2 d1 d2 : UInt32) (gK : Nat → UInt32) (mK : ByteMem)
    (k : Nat) (InvK : Nat → UInt32 → UInt32 → (Nat → UInt32) → ByteMem → Prop) : Prop :=
  (d1 ≠ 0 ∧ d2 = 0 ∧ UnfoldWhnfStep u1 gK mK (fun u1'' g' m' => InvK (k + 1) u1'' u2 g' m')) ∨
  (d1 = 0 ∧ d2 ≠ 0 ∧ UnfoldWhnfStep u2 gK mK (fun u2'' g' m' => InvK (k + 1) u1 u2'' g' m')) ∨
  (d1 ≠ 0 ∧ d2 ≠ 0 ∧ d1 ≠ d2 ∧
    ∃ bH : FuncBody, Decode.decodeBody spec_141.rawBytes = some bH ∧
    ∃ h1 h2 : UInt32,
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [d1], gK, mK, []⟩) bH.instrs
        (FuncPost (fun st' => st'.stack = [h1] ∧ st'.globals = gK ∧ st'.mem = mK)) ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [d2], gK, mK, []⟩) bH.instrs
        (FuncPost (fun st' => st'.stack = [h2] ∧ st'.globals = gK ∧ st'.mem = mK)) ∧
      ((h2 < h1 ∧ UnfoldWhnfStep u1 gK mK (fun u1'' g' m' => InvK (k + 1) u1'' u2 g' m')) ∨
       (h1 < h2 ∧ UnfoldWhnfStep u2 gK mK (fun u2'' g' m' => InvK (k + 1) u1 u2'' g' m')) ∨
       (h1 = h2 ∧ UnfoldWhnfStep u1 gK mK (fun u1'' g1 m1 =>
          UnfoldWhnfStep u2 g1 m1 (fun u2'' g2 m2 => InvK (k + 1) u1'' u2'' g2 m2)))))

/-- Single delta-height unfolding step in the loop of `$r2_is_def_eq_core`. -/
def DeltaHeightStep {env : VEnv} (g37 : UInt32) (n : Nat)
    (InvK : Nat → UInt32 → UInt32 → (Nat → UInt32) → ByteMem → Prop) : Prop :=
  ∀ k < n, ∀ u1 u2 gK mK, InvK k u1 u2 gK mK →
    u1 ≠ u2 ∧ gK 37 = g37 ∧
    ∃ AK : ArenaValid mK gK env [], AK.exprValid u1 ∧ AK.exprValid u2 ∧
      mK.read32 (exprAddr u1) ≠ 8 ∧ mK.read32 (exprAddr u2) ≠ 8 ∧
      ∃ bD : FuncBody, Decode.decodeBody spec_185.rawBytes = some bD ∧
      ∃ d1 d2 : UInt32, d1.toNat < declMaxEntries ∧ d2.toNat < declMaxEntries ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [u1], gK, mK, []⟩) bD.instrs
          (FuncPost (fun st' => st'.stack = [d1] ∧ st'.globals = gK ∧ st'.mem = mK)) ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [u2], gK, mK, []⟩) bD.instrs
          (FuncPost (fun st' => st'.stack = [d2] ∧ st'.globals = gK ∧ st'.mem = mK)) ∧
        (∃ bM : FuncBody, Decode.decodeBody spec_164.rawBytes = some bM ∧
          (∃ r1 : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [mK.read32 ((0x32800004 : UInt32) + (d1 <<< 6))], gK, mK, []⟩) bM.instrs
            (FuncPost (fun st' => st'.stack = [r1] ∧ st'.globals = gK ∧ st'.mem = mK))) ∧
          (∃ r2 : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [mK.read32 ((0x32800004 : UInt32) + (d2 <<< 6))], gK, mK, []⟩) bM.instrs
            (FuncPost (fun st' => st'.stack = [r2] ∧ st'.globals = gK ∧ st'.mem = mK)))) ∧
        DeltaHeightBranch u1 u2 d1 d2 gK mK k InvK

def deltaHeightUnfoldTail : List Instr :=
  [.localGet 11, .i32Const 0, .i32Ne, .localGet 12, .i32Const 0, .i32Ne, .i32And,
   .ifElse .empty [
     .localGet 11, .call FuncId.r2_decl_hints, .localSet 13, .localGet 12,
     .call FuncId.r2_decl_hints, .localSet 14, .i32Const 0, .localSet 15, .localGet 11,
     .localGet 12, .i32Eq, .localGet 13, .localGet 14, .i32GeU, .i32Or,
     .ifElse .empty [
       .localGet 3, .call FuncId.r2_unfold_def_step, .localSet 9, .localGet 9,
       .ifElse .empty [.localGet 9, .call FuncId.whnf_core, .localSet 3, .i32Const 1, .localSet 15] []
     ] [],
     .localGet 11, .localGet 12, .i32Eq, .localGet 14, .localGet 13, .i32GeU, .i32Or,
     .ifElse .empty [
       .localGet 4, .call FuncId.r2_unfold_def_step, .localSet 10, .localGet 10,
       .ifElse .empty [.localGet 10, .call FuncId.whnf_core, .localSet 4, .i32Const 1, .localSet 15] []
     ] [],
     .localGet 15, .i32Eqz, .brIf 2, .br 1
   ] [],
   .localGet 11,
   .ifElse .empty [
     .localGet 3, .call FuncId.r2_unfold_def_step, .localSet 9, .localGet 9, .i32Eqz,
     .brIf 2, .localGet 9, .call FuncId.whnf_core, .localSet 3
   ] [
     .localGet 4, .call FuncId.r2_unfold_def_step, .localSet 10, .localGet 10, .i32Eqz,
     .brIf 2, .localGet 10, .call FuncId.whnf_core, .localSet 4
   ],
   .br 0]

def deltaHeightNatAndTail : List Instr :=
  [.globalGet 37, .i32Const 3, .i32LeU, .localGet 16, .i32Const 4, .i32Eq, .localGet 16,
   .i32Eqz, .localGet 3, .call FuncId.r2_expr_tag, .i32Const 8, .i32Eq, .localGet 4,
   .call FuncId.r2_expr_tag, .i32Const 8, .i32Eq, .i32Or, .localGet 11, .i32Eqz,
   .i32Const 0x32800004, .localGet 11, .i32Const 6, .i32Shl, .i32Add, .i32Load 2 0,
   .call FuncId.red_match_nat_op, .i32Eqz, .i32Or, .localGet 12, .i32Eqz,
   .i32Const 0x32800004, .localGet 12, .i32Const 6, .i32Shl, .i32Add, .i32Load 2 0,
   .call FuncId.red_match_nat_op, .i32Eqz, .i32Or, .i32And, .i32And, .i32And, .i32Or,
   .i32And,
   .ifElse .empty [
     .i32Const 5, .localSet 16, .localGet 3, .call FuncId.r2_expr_flags, .localGet 4,
     .call FuncId.r2_expr_flags, .i32Or, .i32Const 1, .i32And, .i32Eqz,
     .ifElse .empty [
       .localGet 3, .localGet 4, .i32Const 0, .callIndirect 0 0, .localSet 15, .localGet 15,
       .i32Const 0, .i32GeS, .ifElse .empty [.localGet 15, .ret] []
     ] []
   ] [.localGet 16, .i32Const 1, .i32Add, .localSet 16]] ++ deltaHeightUnfoldTail

set_option maxRecDepth 8192 in
theorem delta_height_unfold_tail_wp {gK : Nat → UInt32} {mK : ByteMem} {loc : Nat → UInt32}
    {d1 d2 : UInt32} {k n kM : Nat} {InvK : Nat → UInt32 → UInt32 → (Nat → UInt32) → ByteMem → Prop}
    {Post : Control → ByteState → Prop}
    (hkLt : k < n) (hnLt : n < 2 ^ 30) (hkM : n - k = kM)
    (hl11 : loc 11 = d1) (hl12 : loc 12 = d2) (hl16 : loc 16 = UInt32.ofNat (k + 1))
    (hPost : ∀ s : ByteState, s.stack = [] → InvK (k + 1) (s.locals 3) (s.locals 4) s.globals s.mem →
      s.locals 16 = UInt32.ofNat (k + 1) → n - (s.locals 16).toNat < kM → Post (.br 0) s)
    (hCases : DeltaHeightBranch (loc 3) (loc 4) d1 d2 gK mK k InvK) :
    WasmWP allKernelEnv deltaHeightUnfoldTail ⟨loc, gK, mK, []⟩ Post := by
  have h141 : allKernelEnv FuncId.r2_decl_hints = some spec_141 := rfl
  have h184 : allKernelEnv FuncId.whnf_core = some { numParams := 1, numResults := 1, rawBytes := rawBody_whnf_core } := rfl
  have h186 : allKernelEnv FuncId.r2_unfold_def_step = some spec_186 := rfl
  have hkp1Nat : (UInt32.ofNat (k + 1)).toNat = k + 1 := by change (k + 1) % 2 ^ 32 = k + 1; exact Nat.mod_eq_of_lt (by omega)
  unfold deltaHeightUnfoldTail
  apply wp_localGet; rw [hl11]; apply wp_i32Const; apply wp_i32Ne
  apply wp_localGet; rw [hl12]; apply wp_i32Const; apply wp_i32Ne; apply wp_i32And
  rcases hCases with ⟨hd1Ne0, hd2Eq0, bU, hDecU, hU1⟩ | ⟨hd1Eq0, hd2Ne0, bU, hDecU, hU2⟩ | ⟨hd1Ne0, hd2Ne0, hdNe, bH, hDecH, h1, h2, hH1, hH2, hHCase⟩
  · rw [hd2Eq0]; apply wp_ifElse_false (by simp [boolToU32]); apply wp_nil
    apply wp_localGet; rw [hl11]; apply wp_ifElse_true (by simp [bne_iff_ne, hd1Ne0])
    apply wp_localGet; refine wp_call h186 hDecU (by rfl) (hU1 _ rfl) ?_
    rintro stU ⟨u1', hu1'0, hstkU, hW1⟩; refine ⟨[u1'], by simp [hstkU, spec_186, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
    apply wp_brIf (fun h => by simp [beq_false_of_ne hu1'0, boolToU32] at h); intro _
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
    refine wp_call h184 decode_whnf_core (by rfl) (hW1 _ rfl) ?_
    rintro stW ⟨u1'', hstkW, hInvNext⟩; refine ⟨[u1''], by simp [hstkW, takeResults], ?_⟩
    apply wp_localSet; apply wp_nil; apply wp_br; apply hPost
    · rfl
    · simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hInvNext
    · simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl16]
    · simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl16, hkp1Nat]; omega
  · rw [hd1Eq0]; apply wp_ifElse_false (by simp [boolToU32]); apply wp_nil
    apply wp_localGet; rw [hl11, hd1Eq0]; apply wp_ifElse_false (by decide)
    apply wp_localGet; refine wp_call h186 hDecU (by rfl) (hU2 _ rfl) ?_
    rintro stU ⟨u2', hu2'0, hstkU, hW2⟩; refine ⟨[u2'], by simp [hstkU, spec_186, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
    apply wp_brIf (fun h => by simp [beq_false_of_ne hu2'0, boolToU32] at h); intro _
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
    refine wp_call h184 decode_whnf_core (by rfl) (hW2 _ rfl) ?_
    rintro stW ⟨u2'', hstkW, hInvNext⟩; refine ⟨[u2''], by simp [hstkW, takeResults], ?_⟩
    apply wp_localSet; apply wp_nil; apply wp_br; apply hPost
    · rfl
    · simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hInvNext
    · simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl16]
    · simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl16, hkp1Nat]; omega
  · apply wp_ifElse_true (by simp [bne_iff_ne, hd1Ne0, hd2Ne0, boolToU32])
    apply wp_localGet; rw [hl11]; refine wp_call h141 hDecH (by rfl) (hH1 _ rfl) ?_
    rintro stH1 ⟨hstkH1, hgH1, hmH1⟩; rw [hgH1, hmH1]; refine ⟨[h1], by simp [hstkH1, spec_141, takeResults], ?_⟩; apply wp_localSet
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl12]
    refine wp_call h141 hDecH (by rfl) (hH2 _ rfl) ?_
    rintro stH2 ⟨hstkH2, hgH2, hmH2⟩; rw [hgH2, hmH2]; refine ⟨[h2], by simp [hstkH2, spec_141, takeResults], ?_⟩; apply wp_localSet
    apply wp_i32Const; apply wp_localSet
    apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_localGet; apply wp_localGet; apply wp_i32GeU; apply wp_i32Or
    simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl11, hl12]
    rcases hHCase with ⟨hgt, bU, hDecU, hU1⟩ | ⟨hlt, bU, hDecU, hU2⟩ | ⟨heq, bU1, hDecU1, hU12⟩
    · have hge1 : h2 ≤ h1 := UInt32.le_of_lt hgt
      have hge2F : ¬(h1 ≤ h2) := fun h => by rw [UInt32.le_iff_toNat_le] at h; rw [UInt32.lt_iff_toNat_lt] at hgt; omega
      apply wp_ifElse_true (by simp [hge1, boolToU32])
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine wp_call h186 hDecU (by rfl) (hU1 _ rfl) ?_
      rintro stU ⟨u1', hu1'0, hstkU, hW1⟩; refine ⟨[u1'], by simp [hstkU, spec_186, takeResults], ?_⟩
      apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
      apply wp_ifElse_true (by simp [bne_iff_ne, hu1'0])
      apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
      refine wp_call h184 decode_whnf_core (by rfl) (hW1 _ rfl) ?_
      rintro stW ⟨u1'', hstkW, hInvNext⟩; refine ⟨[u1''], by simp [hstkW, takeResults], ?_⟩
      apply wp_localSet; apply wp_i32Const; apply wp_localSet; apply wp_nil; apply wp_nil
      apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_localGet; apply wp_localGet; apply wp_i32GeU; apply wp_i32Or
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl11, hl12]
      apply wp_ifElse_false (by simp [beq_false_of_ne hdNe, hge2F, boolToU32]); apply wp_nil
      apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
      refine wp_brIf (fun h => by cases h) (fun _ => by
        apply wp_br; apply hPost
        · rfl
        · simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hInvNext
        · simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl16]
        · simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl16, hkp1Nat]; omega)
    · have hge1F : ¬(h2 ≤ h1) := fun h => by rw [UInt32.le_iff_toNat_le] at h; rw [UInt32.lt_iff_toNat_lt] at hlt; omega
      have hge2 : h1 ≤ h2 := UInt32.le_of_lt hlt
      apply wp_ifElse_false (by simp [beq_false_of_ne hdNe, hge1F, boolToU32]); apply wp_nil
      apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_localGet; apply wp_localGet; apply wp_i32GeU; apply wp_i32Or
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl11, hl12]
      apply wp_ifElse_true (by simp [hge2, boolToU32])
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine wp_call h186 hDecU (by rfl) (hU2 _ rfl) ?_
      rintro stU ⟨u2', hu2'0, hstkU, hW2⟩; refine ⟨[u2'], by simp [hstkU, spec_186, takeResults], ?_⟩
      apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
      apply wp_ifElse_true (by simp [bne_iff_ne, hu2'0])
      apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
      refine wp_call h184 decode_whnf_core (by rfl) (hW2 _ rfl) ?_
      rintro stW ⟨u2'', hstkW, hInvNext⟩; refine ⟨[u2''], by simp [hstkW, takeResults], ?_⟩
      apply wp_localSet; apply wp_i32Const; apply wp_localSet; apply wp_nil; apply wp_nil
      apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
      refine wp_brIf (fun h => by cases h) (fun _ => by
        apply wp_br; apply hPost
        · rfl
        · simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hInvNext
        · simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl16]
        · simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl16, hkp1Nat]; omega)
    · subst heq
      apply wp_ifElse_true (by simp [boolToU32])
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine wp_call h186 hDecU1 (by rfl) (hU12 _ rfl) ?_
      rintro stU1 ⟨u1', hu1'0, hstkU1, hW1⟩; refine ⟨[u1'], by simp [hstkU1, spec_186, takeResults], ?_⟩
      apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
      apply wp_ifElse_true (by simp [bne_iff_ne, hu1'0])
      apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
      refine wp_call h184 decode_whnf_core (by rfl) (hW1 _ rfl) ?_
      rintro stW1 ⟨u1'', hstkW1, bU2, hDecU2, hU2⟩; refine ⟨[u1''], by simp [hstkW1, takeResults], ?_⟩
      apply wp_localSet; apply wp_i32Const; apply wp_localSet; apply wp_nil; apply wp_nil
      apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_localGet; apply wp_localGet; apply wp_i32GeU; apply wp_i32Or
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl11, hl12]
      apply wp_ifElse_true (by simp [boolToU32])
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine wp_call h186 hDecU2 (by rfl) (hU2 _ rfl) ?_
      rintro stU2 ⟨u2', hu2'0, hstkU2, hW2⟩; refine ⟨[u2'], by simp [hstkU2, spec_186, takeResults], ?_⟩
      apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
      apply wp_ifElse_true (by simp [bne_iff_ne, hu2'0])
      apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
      refine wp_call h184 decode_whnf_core (by rfl) (hW2 _ rfl) ?_
      rintro stW2 ⟨u2'', hstkW2, hInvNext⟩; refine ⟨[u2''], by simp [hstkW2, takeResults], ?_⟩
      apply wp_localSet; apply wp_i32Const; apply wp_localSet; apply wp_nil; apply wp_nil
      apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
      refine wp_brIf (fun h => by cases h) (fun _ => by
        apply wp_br; apply hPost
        · rfl
        · simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hInvNext
        · simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl16]
        · simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl16, hkp1Nat]; omega)

end Proofs.Completeness
