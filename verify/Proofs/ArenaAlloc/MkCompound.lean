import Proofs.ArenaAlloc.ExprIntern

namespace Proofs.ArenaAlloc

open Wasm Kernel Spec Generated.Vertical Proofs.ByteSteps Proofs.VerticalCore Proofs.VerticalMid
open Wasm.Hoare Wasm.VCG Generated.All

theorem decode_spec_72 :
    Decode.decodeBody spec_72.rawBytes = some ⟨1,
      [.i32Const 261, .localGet 0, .call FuncId.hash_mix, .localSet 4,
       .localGet 4, .localGet 1, .call FuncId.hash_mix, .localSet 4,
       .localGet 4, .localGet 2, .call FuncId.hash_mix, .localSet 4,
       .localGet 4, .localGet 3, .call FuncId.hash_mix, .localSet 4,
       .i32Const 5, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
       .localGet 4, .i32Const 0, .i32Const 0, .call FuncId.expr_intern]⟩ := rfl

theorem decode_spec_73 :
    Decode.decodeBody spec_73.rawBytes = some ⟨1,
      [.i32Const 262, .localGet 0, .call FuncId.hash_mix, .localSet 4,
       .localGet 4, .localGet 1, .call FuncId.hash_mix, .localSet 4,
       .localGet 4, .localGet 2, .call FuncId.hash_mix, .localSet 4,
       .localGet 4, .localGet 3, .call FuncId.hash_mix, .localSet 4,
       .i32Const 6, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
       .localGet 4, .i32Const 0, .i32Const 0, .call FuncId.expr_intern]⟩ := rfl

theorem decode_spec_74 :
    Decode.decodeBody spec_74.rawBytes = some ⟨1,
      [.i32Const 263, .localGet 0, .call FuncId.hash_mix, .localSet 4,
       .localGet 4, .localGet 1, .call FuncId.hash_mix, .localSet 4,
       .localGet 4, .localGet 2, .call FuncId.hash_mix, .localSet 4,
       .localGet 4, .localGet 3, .call FuncId.hash_mix, .localSet 4,
       .i32Const 7, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
       .localGet 4, .i32Const 0, .i32Const 0, .call FuncId.expr_intern]⟩ := rfl

theorem decode_spec_78 :
    Decode.decodeBody spec_78.rawBytes = some ⟨1,
      [.i32Const 266, .localGet 0, .call FuncId.hash_mix, .localSet 3,
       .localGet 3, .localGet 1, .call FuncId.hash_mix, .localSet 3,
       .localGet 3, .localGet 2, .call FuncId.hash_mix, .localSet 3,
       .i32Const 10, .localGet 0, .localGet 1, .localGet 2, .i32Const 0,
       .localGet 3, .i32Const 0, .i32Const 0, .call FuncId.expr_intern]⟩ := rfl

theorem decode_spec_79 :
    Decode.decodeBody spec_79.rawBytes = some ⟨1,
      [.i32Const 267, .localGet 0, .call FuncId.hash_mix, .localSet 1,
       .i32Const 11, .localGet 0, .i32Const 0, .i32Const 0, .i32Const 0,
       .localGet 1, .i32Const 0, .i32Const 0, .call FuncId.expr_intern]⟩ := rfl

/-- Hash computed by `$expr_mk_unary_cached`. -/

def quadHash (seed a b c d : UInt32) : UInt32 :=
  hashMixVal (hashMixVal (hashMixVal (hashMixVal seed a) b) c) d

/-- Hash computed by `$expr_mk_proj`. -/
def projHash (a b c : UInt32) : UInt32 :=
  hashMixVal (hashMixVal (hashMixVal 266 a) b) c


set_option maxRecDepth 8192 in
/-- Shared Hoare triple for 4-arg constructors (`$expr_mk_lam`, `$expr_mk_forall`, `$expr_mk_let`) on a miss. -/
private theorem expr_mk_quad_miss_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (seed tag a b c d : UInt32) {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a b c d 0 0 newExpr)
    (hReady : ExprAllocReady A)
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 16777215)
    (hEmpty : m.read32 (((exprHtSlotIdx (quadHash seed a b c d) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 16777215 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat) :
    let id := g 3
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [a, b, c, d], g, m, []⟩)
      [.i32Const seed, .localGet 0, .call FuncId.hash_mix, .localSet 4,
       .localGet 4, .localGet 1, .call FuncId.hash_mix, .localSet 4,
       .localGet 4, .localGet 2, .call FuncId.hash_mix, .localSet 4,
       .localGet 4, .localGet 3, .call FuncId.hash_mix, .localSet 4,
       .i32Const tag, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
       .localGet 4, .i32Const 0, .i32Const 0, .call FuncId.expr_intern]
      (FuncPost (fun st' =>
        st'.stack = [id] ∧ st'.globals = setAt g 3 (id + 1) ∧
        Modifies (ExprInternModRegion id) (fun i => i = 3)
          ⟨initLocals [a, b, c, d], g, m, []⟩ st' ∧
        st'.mem.read32 (exprAddr id) = tag ∧
        st'.mem.read32 (exprAddr id + 4) = a ∧
        st'.mem.read32 (exprAddr id + 8) = b ∧
        st'.mem.read32 (exprAddr id + 12) = c ∧
        st'.mem.read32 (exprAddr id + 16) = d ∧
        (st'.mem.read32 (exprAddr id + 24)).toNat = newExpr.looseBVarRange ∧
        FmaxBitInv st'.mem id ∧
        ((st'.mem.read32 (exprAddr id + 28) &&& 1) != 0) = newExpr.containsFVar ∧
        exprHasLpBit st'.mem id = newExpr.hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ id → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
  have hcall20 : allKernelEnv 20 = some spec_20 := rfl
  have hcall55 : allKernelEnv 55 = some spec_55 := rfl
  dsimp only; rintro _ rfl; unfold FuncPost; wasm_vcg
  wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv seed a g m)
  · simp [initLocals]
  · intro st1 ⟨hstk1, hg1, hm1⟩
    refine ⟨[hashMixVal seed a], by rw [hstk1]; rfl, ?_⟩
    rw [hg1, hm1]; wasm_vcg
    wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv (hashMixVal seed a) b g m)
    · simp [setAt, initLocals]
    · intro st2 ⟨hstk2, hg2, hm2⟩
      refine ⟨[hashMixVal (hashMixVal seed a) b], by rw [hstk2]; rfl, ?_⟩
      rw [hg2, hm2]; wasm_vcg
      wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv (hashMixVal (hashMixVal seed a) b) c g m)
      · simp [setAt, initLocals]
      · intro st3 ⟨hstk3, hg3, hm3⟩
        refine ⟨[hashMixVal (hashMixVal (hashMixVal seed a) b) c], by rw [hstk3]; rfl, ?_⟩
        rw [hg3, hm3]; wasm_vcg
        wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv (hashMixVal (hashMixVal (hashMixVal seed a) b) c) d g m)
        · simp [setAt, initLocals]
        · intro st4 ⟨hstk4, hg4, hm4⟩
          refine ⟨[quadHash seed a b c d], by rw [hstk4]; rfl, ?_⟩
          rw [hg4, hm4]; wasm_vcg
          wasm_call hcall55 decode_spec_55
            (expr_intern_miss_triple A tag a b c d (quadHash seed a b c d) 0 0 hspec hReady hPers hMask hEmpty hNoRehash)
          · simp [setAt, initLocals]
          · intro st5 ⟨hstk5, hg5, hmod5, ht5, ha5, hb5, hc5, hd5, hlbr5, hf5, hfv5, hlp5, hlpO5⟩
            refine ⟨[g 3], by rw [hstk5]; rfl, ?_⟩
            rw [hg5]; wasm_vcg
            exact ⟨rfl, ⟨hmod5.1, hmod5.2.1, fun i hi => by rw [← hg5]; exact hmod5.2.2 i hi⟩,
                   ht5, ha5, hb5, hc5, hd5, hlbr5, hf5, hfv5, hlp5, hlpO5⟩

/-- **Flagship A0 Theorem (`$expr_mk_lam` MISS/ALLOC)**: Real compiled `spec_72` bytecode over `ByteMem`
    allocates a `Lam` node at `g 3`, extends `ArenaValid`, and denotes `.lam name (A.denoteExpr ty) (A.denoteExpr body) bi`. -/
theorem expr_mk_lam_miss_sound {m g envV lctx} (A : ArenaValid m g envV lctx)
    (name ty body bi res : UInt32) (fuel : Nat) (g' : Nat → UInt32) (m' : ByteMem)
    (htyV : A.exprValid ty) (hbodyV : A.exprValid body)
    (hReady : ExprAllocReady A) (hPers : g 13 = 2147483647) (hMask : (g 19).toNat ≤ 16777215)
    (hEmpty : m.read32 (((exprHtSlotIdx (quadHash 261 name ty body bi) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 16777215 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hExec : byteExecRaw allKernelEnv fuel spec_72.rawBytes [name, ty, body, bi] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = .lam name (A.denoteExpr ty) (A.denoteExpr body) bi ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have hspec : ValidNewExpr A 5 name ty body bi 0 0 (.lam name (A.denoteExpr ty) (A.denoteExpr body) bi) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, htyV, hbodyV, rfl⟩))))
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_72
      (expr_mk_quad_miss_triple A 261 5 name ty body bi hspec hReady hPers hMask hEmpty hNoRehash) rfl hExec
  rw [hst0] at hstk; cases hstk; rw [hg0] at hg; subst hg; subst hm
  have hmod' : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  exact ⟨rfl, rfl, ArenaValid.of_intern_miss A hspec hReady hmod' ht ha' hb' hc' hd' hlbr hfmax hfv hlp hlpO⟩

/-- **Flagship A0 Theorem (`$expr_mk_forall` MISS/ALLOC)**: Real compiled `spec_73` bytecode over `ByteMem`
    allocates a `ForallE` node at `g 3`, extends `ArenaValid`, and denotes `.forallE name (A.denoteExpr ty) (A.denoteExpr body) bi`. -/
theorem expr_mk_forall_miss_sound {m g envV lctx} (A : ArenaValid m g envV lctx)
    (name ty body bi res : UInt32) (fuel : Nat) (g' : Nat → UInt32) (m' : ByteMem)
    (htyV : A.exprValid ty) (hbodyV : A.exprValid body)
    (hReady : ExprAllocReady A) (hPers : g 13 = 2147483647) (hMask : (g 19).toNat ≤ 16777215)
    (hEmpty : m.read32 (((exprHtSlotIdx (quadHash 262 name ty body bi) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 16777215 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hExec : byteExecRaw allKernelEnv fuel spec_73.rawBytes [name, ty, body, bi] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = .forallE name (A.denoteExpr ty) (A.denoteExpr body) bi ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have hspec : ValidNewExpr A 6 name ty body bi 0 0 (.forallE name (A.denoteExpr ty) (A.denoteExpr body) bi) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, htyV, hbodyV, rfl⟩)))))
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_73
      (expr_mk_quad_miss_triple A 262 6 name ty body bi hspec hReady hPers hMask hEmpty hNoRehash) rfl hExec
  rw [hst0] at hstk; cases hstk; rw [hg0] at hg; subst hg; subst hm
  have hmod' : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  exact ⟨rfl, rfl, ArenaValid.of_intern_miss A hspec hReady hmod' ht ha' hb' hc' hd' hlbr hfmax hfv hlp hlpO⟩

/-- **Flagship A0 Theorem (`$expr_mk_let` MISS/ALLOC)**: Real compiled `spec_74` bytecode over `ByteMem`
    allocates a `LetE` node at `g 3`, extends `ArenaValid`, and denotes `.letE name (A.denoteExpr ty) (A.denoteExpr val) (A.denoteExpr body)`. -/
theorem expr_mk_let_miss_sound {m g envV lctx} (A : ArenaValid m g envV lctx)
    (name ty val body res : UInt32) (fuel : Nat) (g' : Nat → UInt32) (m' : ByteMem)
    (htyV : A.exprValid ty) (hvalV : A.exprValid val) (hbodyV : A.exprValid body)
    (hReady : ExprAllocReady A) (hPers : g 13 = 2147483647) (hMask : (g 19).toNat ≤ 16777215)
    (hEmpty : m.read32 (((exprHtSlotIdx (quadHash 263 name ty val body) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 16777215 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hExec : byteExecRaw allKernelEnv fuel spec_74.rawBytes [name, ty, val, body] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = .letE name (A.denoteExpr ty) (A.denoteExpr val) (A.denoteExpr body) ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have hspec : ValidNewExpr A 7 name ty val body 0 0 (.letE name (A.denoteExpr ty) (A.denoteExpr val) (A.denoteExpr body)) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, htyV, hvalV, hbodyV, rfl⟩))))))
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_74
      (expr_mk_quad_miss_triple A 263 7 name ty val body hspec hReady hPers hMask hEmpty hNoRehash) rfl hExec
  rw [hst0] at hstk; cases hstk; rw [hg0] at hg; subst hg; subst hm
  have hmod' : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  exact ⟨rfl, rfl, ArenaValid.of_intern_miss A hspec hReady hmod' ht ha' hb' hc' hd' hlbr hfmax hfv hlp hlpO⟩

set_option maxRecDepth 8192 in
/-- **Flagship A0 Theorem (`$expr_mk_proj` MISS/ALLOC)**: Real compiled `spec_78` bytecode over `ByteMem`
    allocates a `Proj` node at `g 3`, extends `ArenaValid`, and denotes `.proj sName idx.toNat (A.denoteExpr struct)`. -/
theorem expr_mk_proj_miss_sound {m g envV lctx} (A : ArenaValid m g envV lctx)
    (sName idx struct res : UInt32) (fuel : Nat) (g' : Nat → UInt32) (m' : ByteMem)
    (hsV : A.exprValid struct)
    (hReady : ExprAllocReady A) (hPers : g 13 = 2147483647) (hMask : (g 19).toNat ≤ 16777215)
    (hEmpty : m.read32 (((exprHtSlotIdx (projHash sName idx struct) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 16777215 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hExec : byteExecRaw allKernelEnv fuel spec_78.rawBytes [sName, idx, struct] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = .proj sName idx (A.denoteExpr struct) ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have hspec : ValidNewExpr A 10 sName idx struct 0 0 0 (.proj sName idx (A.denoteExpr struct)) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hsV, rfl⟩)))))))
  have hcall20 : allKernelEnv 20 = some spec_20 := rfl
  have hcall55 : allKernelEnv 55 = some spec_55 := rfl
  have hTr : WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [sName, idx, struct], g, m, []⟩)
      [.i32Const 266, .localGet 0, .call FuncId.hash_mix, .localSet 3,
       .localGet 3, .localGet 1, .call FuncId.hash_mix, .localSet 3,
       .localGet 3, .localGet 2, .call FuncId.hash_mix, .localSet 3,
       .i32Const 10, .localGet 0, .localGet 1, .localGet 2, .i32Const 0,
       .localGet 3, .i32Const 0, .i32Const 0, .call FuncId.expr_intern]
      (FuncPost (fun st' =>
        st'.stack = [g 3] ∧ st'.globals = setAt g 3 (g 3 + 1) ∧
        Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
          ⟨initLocals [sName, idx, struct], g, m, []⟩ st' ∧
        st'.mem.read32 (exprAddr (g 3)) = 10 ∧
        st'.mem.read32 (exprAddr (g 3) + 4) = sName ∧
        st'.mem.read32 (exprAddr (g 3) + 8) = idx ∧
        st'.mem.read32 (exprAddr (g 3) + 12) = struct ∧
        st'.mem.read32 (exprAddr (g 3) + 16) = 0 ∧
        (st'.mem.read32 (exprAddr (g 3) + 24)).toNat = (VExpr.proj sName idx (A.denoteExpr struct)).looseBVarRange ∧
        FmaxBitInv st'.mem (g 3) ∧
        ((st'.mem.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = (VExpr.proj sName idx (A.denoteExpr struct)).containsFVar ∧
        exprHasLpBit st'.mem (g 3) = (VExpr.proj sName idx (A.denoteExpr struct)).hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
    rintro _ rfl; unfold FuncPost; wasm_vcg
    wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv 266 sName g m)
    · simp [initLocals]
    · intro st1 ⟨hstk1, hg1, hm1⟩
      refine ⟨[hashMixVal 266 sName], by rw [hstk1]; rfl, ?_⟩
      rw [hg1, hm1]; wasm_vcg
      wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv (hashMixVal 266 sName) idx g m)
      · simp [setAt, initLocals]
      · intro st2 ⟨hstk2, hg2, hm2⟩
        refine ⟨[hashMixVal (hashMixVal 266 sName) idx], by rw [hstk2]; rfl, ?_⟩
        rw [hg2, hm2]; wasm_vcg
        wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv (hashMixVal (hashMixVal 266 sName) idx) struct g m)
        · simp [setAt, initLocals]
        · intro st3 ⟨hstk3, hg3, hm3⟩
          refine ⟨[projHash sName idx struct], by rw [hstk3]; rfl, ?_⟩
          rw [hg3, hm3]; wasm_vcg
          wasm_call hcall55 decode_spec_55
            (expr_intern_miss_triple A 10 sName idx struct 0 (projHash sName idx struct) 0 0 hspec hReady hPers hMask hEmpty hNoRehash)
          · simp [setAt, initLocals]
          · intro st4 ⟨hstk4, hg4, hmod4, ht4, ha4, hb4, hc4, hd4, hlbr4, hf4, hfv4, hlp4, hlpO4⟩
            refine ⟨[g 3], by rw [hstk4]; rfl, ?_⟩
            rw [hg4]; wasm_vcg
            exact ⟨rfl, ⟨hmod4.1, hmod4.2.1, fun i hi => by rw [← hg4]; exact hmod4.2.2 i hi⟩,
                   ht4, ha4, hb4, hc4, hd4, hlbr4, hf4, hfv4, hlp4, hlpO4⟩
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_78 hTr rfl hExec
  rw [hst0] at hstk; cases hstk; rw [hg0] at hg; subst hg; subst hm
  have hmod' : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  exact ⟨rfl, rfl, ArenaValid.of_intern_miss A hspec hReady hmod' ht ha' hb' hc' hd' hlbr hfmax hfv hlp hlpO⟩

set_option maxRecDepth 8192 in
/-- **Flagship A0 Theorem (`$expr_mk_mdata` MISS/ALLOC)**: Real compiled `spec_79` bytecode over `ByteMem`
    allocates an `MData` node at `g 3`, extends `ArenaValid`, and denotes `.mdata (A.denoteExpr inner)`. -/
theorem expr_mk_mdata_miss_sound {m g envV lctx} (A : ArenaValid m g envV lctx)
    (inner res : UInt32) (fuel : Nat) (g' : Nat → UInt32) (m' : ByteMem)
    (hiV : A.exprValid inner)
    (hReady : ExprAllocReady A) (hPers : g 13 = 2147483647) (hMask : (g 19).toNat ≤ 16777215)
    (hEmpty : m.read32 (((exprHtSlotIdx (hashMixVal 267 inner) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 16777215 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hExec : byteExecRaw allKernelEnv fuel spec_79.rawBytes [inner] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = .mdata (A.denoteExpr inner) ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have hspec : ValidNewExpr A 11 inner 0 0 0 0 0 (.mdata (A.denoteExpr inner)) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, hiV, rfl⟩)))))))
  have hcall20 : allKernelEnv 20 = some spec_20 := rfl
  have hcall55 : allKernelEnv 55 = some spec_55 := rfl
  have hTr : WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [inner], g, m, []⟩)
      [.i32Const 267, .localGet 0, .call FuncId.hash_mix, .localSet 1,
       .i32Const 11, .localGet 0, .i32Const 0, .i32Const 0, .i32Const 0,
       .localGet 1, .i32Const 0, .i32Const 0, .call FuncId.expr_intern]
      (FuncPost (fun st' =>
        st'.stack = [g 3] ∧ st'.globals = setAt g 3 (g 3 + 1) ∧
        Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
          ⟨initLocals [inner], g, m, []⟩ st' ∧
        st'.mem.read32 (exprAddr (g 3)) = 11 ∧
        st'.mem.read32 (exprAddr (g 3) + 4) = inner ∧
        st'.mem.read32 (exprAddr (g 3) + 8) = 0 ∧
        st'.mem.read32 (exprAddr (g 3) + 12) = 0 ∧
        st'.mem.read32 (exprAddr (g 3) + 16) = 0 ∧
        (st'.mem.read32 (exprAddr (g 3) + 24)).toNat = (VExpr.mdata (A.denoteExpr inner)).looseBVarRange ∧
        FmaxBitInv st'.mem (g 3) ∧
        ((st'.mem.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = (VExpr.mdata (A.denoteExpr inner)).containsFVar ∧
        exprHasLpBit st'.mem (g 3) = (VExpr.mdata (A.denoteExpr inner)).hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
    rintro _ rfl; unfold FuncPost; wasm_vcg
    wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv 267 inner g m)
    · simp [initLocals]
    · intro st1 ⟨hstk1, hg1, hm1⟩
      refine ⟨[hashMixVal 267 inner], by rw [hstk1]; rfl, ?_⟩
      rw [hg1, hm1]; wasm_vcg
      wasm_call hcall55 decode_spec_55
        (expr_intern_miss_triple A 11 inner 0 0 0 (hashMixVal 267 inner) 0 0 hspec hReady hPers hMask hEmpty hNoRehash)
      · simp [setAt, initLocals]
      · intro st2 ⟨hstk2, hg2, hmod2, ht2, ha2, hb2, hc2, hd2, hlbr2, hf2, hfv2, hlp2, hlpO2⟩
        refine ⟨[g 3], by rw [hstk2]; rfl, ?_⟩
        rw [hg2]; wasm_vcg
        exact ⟨rfl, ⟨hmod2.1, hmod2.2.1, fun i hi => by rw [← hg2]; exact hmod2.2.2 i hi⟩,
               ht2, ha2, hb2, hc2, hd2, hlbr2, hf2, hfv2, hlp2, hlpO2⟩
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_79 hTr rfl hExec
  rw [hst0] at hstk; cases hstk; rw [hg0] at hg; subst hg; subst hm
  have hmod' : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  exact ⟨rfl, rfl, ArenaValid.of_intern_miss A hspec hReady hmod' ht ha' hb' hc' hd' hlbr hfmax hfv hlp hlpO⟩


end Proofs.ArenaAlloc
