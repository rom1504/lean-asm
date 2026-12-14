import Proofs.Completeness.WhnfDeltaConstComplete
import Proofs.SubstSound

/-!
  `Proofs.Completeness.Inst1AllocComplete` — Real-Bytecode Arbitrary-Depth `$r2_rebuild_app`
  (`spec_152`) & Allocating `$expr_instantiate1` (`spec_86`, 245 B) Completeness on
  `Generated.All.allKernelEnv` under size-indexed `ArenaBudget` + `ArenaMono` + `CompleteState`:
  1. `r2_rebuild_app_n_complete_allKernelEnv`: arbitrary-depth (`n ≥ 0`) `$r2_rebuild_app`.
  2. `expr_instantiate1_bvar_succ_complete_allKernelEnv`: allocating `BVar (k + 1)` via `$expr_mk_bvar`.
  3. `expr_instantiate1_app_alloc_complete_allKernelEnv`: allocating `App f (BVar 0)` via `$expr_mk_app`.
  4. `expr_instantiate1_traverse_complete_allKernelEnv`: general `$expr_traverse` fallback.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.WhnfDefEqSound Proofs.SubstSound

-- =============================================================================
-- 1. Arbitrary-Depth (`n ≥ 0`) `$r2_rebuild_app` (`spec_152`) Completeness
-- =============================================================================

/-- Recursive spine contract for `$r2_rebuild_app(cur, baseSp)` (`spec_152`) over `n` arguments
    on the `g 9` work stack under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
def RebuildAppSpine (env : VEnv) :
    ∀ (_n : Nat) {m : ByteMem} {g : Nat → UInt32}, CompleteState m g env → Nat → Nat → Nat → UInt32 → UInt32 → Nat → Nat → Prop
  | 0, m, g, S, l, e, d, cur, baseSp, lOut, eOut =>
      lOut = l ∧ eOut = e ∧ g 9 = baseSp ∧ ArenaBudget m g l e d ∧ S.f3.arena.exprValid cur
  | n + 1, m, g, S, l1, e1, d, cur, baseSp, l3, e3 =>
      baseSp.toNat + 4 ≤ (g 9).toNat ∧ (g 9).toNat ≤ Kernel.memSizeBytes ∧
      ArenaBudget m g l1 e1 d ∧
      ∃ l2 e2 : Nat, ∃ bApp : FuncBody, Decode.decodeBody spec_70.rawBytes = some bApp ∧
      ∃ nxt : UInt32,
        WasmTriple allKernelEnv
          (fun st => st = ⟨initLocals [cur, m.read32 (g 9 - 4)], setAt g 9 (g 9 - 4), m, []⟩)
          bApp.instrs
          (FuncPost (fun st' => st'.stack = [nxt] ∧ st'.globals 9 = g 9 - 4 ∧ st'.globals 22 = g 22 ∧
            ArenaBudget st'.mem st'.globals l2 e2 d ∧
            ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
              S1.f3.arena.exprValid nxt ∧
              S1.f3.arena.denoteExpr nxt = .app (S.f3.arena.denoteExpr cur) (S.f3.arena.denoteExpr (m.read32 (g 9 - 4))) ∧
              RebuildAppSpine env n S1 l2 e2 d nxt baseSp l3 e3))

set_option maxRecDepth 8192 in
/-- **Real-Bytecode Arbitrary-Depth `$r2_rebuild_app` (`spec_152`) Completeness on `allKernelEnv`**:
    for any `n ≥ 0` arguments on the `g 9` work stack above `baseSp`, pops all `n` arguments and
    rebuilds the application spine via `$expr_mk_app` (`spec_70`) under `ArenaBudget` + `ArenaMono`. -/
theorem r2_rebuild_app_n_complete_allKernelEnv {env : VEnv} {l2 e2 d : Nat} {baseSp : UInt32}
    {n : Nat} {m : ByteMem} {g : Nat → UInt32} {l1 e1 : Nat} {cur : UInt32}
    (S0 : CompleteState m g env)
    (hSp : RebuildAppSpine env n S0 l1 e1 d cur baseSp l2 e2) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [cur, baseSp], g, m, []⟩) r2RebuildAppInstrs
      (FuncPost (fun st' => ∃ res : UInt32, st'.stack = [res] ∧ st'.globals 9 = baseSp ∧ st'.globals 22 = g 22 ∧
        ArenaBudget st'.mem st'.globals l2 e2 d ∧
        ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S0.f3.arena S2.f3.arena ∧
          S2.f3.arena.exprValid res)) := by
  have h70 : allKernelEnv FuncId.expr_mk_app = some { numParams := 2, numResults := 1, rawBytes := spec_70.rawBytes } := rfl
  rintro _ rfl; unfold r2RebuildAppInstrs FuncPost; apply wp_block
  let Inv : StatePred := fun s => s.stack = [] ∧ s.locals 1 = baseSp ∧ s.globals 22 = g 22 ∧
    ∃ k l e, ∃ S : CompleteState s.mem s.globals env, ArenaMono S0.f3.arena S.f3.arena ∧
      RebuildAppSpine env k S l e d (s.locals 0) baseSp l2 e2
  let meas : ByteState → Nat := fun s => (s.globals 9).toNat - baseSp.toNat
  refine wp_loop Inv meas ⟨rfl, by simp [initLocals], rfl, n, l1, e1, S0, ArenaMono.refl _, hSp⟩ ?_
  intro k s ⟨⟨hstk, hl1, hg22, rem, lCur, eCur, SC, hMonoC, hSpC⟩, hm⟩
  rcases s with ⟨loc, gs, ms, stks⟩; dsimp only at hstk hl1 hg22 hMonoC hSpC hm; subst hstk
  cases rem with
  | zero =>
    obtain ⟨rfl, rfl, hSpEq, BD, hcurV⟩ := hSpC
    apply wp_globalGet; rw [hSpEq]; apply wp_localGet; rw [hl1]; apply wp_i32LeU
    refine wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32] at h)
    apply wp_localGet; apply wp_nil
    exact ⟨Or.inl rfl, loc 0, rfl, hSpEq, hg22, BD, SC, hMonoC, hcurV⟩
  | succ rem' =>
    obtain ⟨hSpLo, hSpHi, BS, lMid, eMid, bApp, hDecApp, nxt, hAppTr⟩ := hSpC
    have hleF : ¬(gs 9 ≤ baseSp) := by rw [UInt32.le_iff_toNat_le]; omega
    apply wp_globalGet; apply wp_localGet; rw [hl1]; apply wp_i32LeU
    refine wp_brIf (fun h => by simp [hleF, boolToU32] at h) (fun _ => ?_)
    apply wp_globalGet; apply wp_i32Const; apply wp_i32Sub; apply wp_globalSet
    apply wp_localGet; apply wp_globalGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
    have h4n : (4 : UInt32).toNat = 4 := rfl
    have hsub : (gs 9 - 4).toNat = (gs 9).toNat - 4 := by
      rw [UInt32.toNat_sub_of_le (gs 9) 4 (by rw [UInt32.le_iff_toNat_le, h4n]; omega), h4n]
    have hsz : Kernel.memSizeBytes ≤ ms.sizeBytes := SC.f3.arena.mem_size; have hms : Kernel.memSizeBytes = 2147483648 := rfl
    apply wp_i32Load0 (by omega)
    refine wp_call h70 hDecApp (by rfl) (hAppTr _ rfl) ?_
    rintro st1 ⟨hstk1, hg9', hg22', B1, S1, hMono1, _, _, hSp1⟩
    refine ⟨[nxt], by simp [hstk1, takeResults], ?_⟩; apply wp_localSet; apply wp_br
    refine ⟨⟨rfl, by simp [setAt, hl1], by rw [hg22', hg22], rem', lMid, eMid, S1, hMonoC.trans hMono1, by simp [setAt]; exact hSp1⟩, ?_⟩
    dsimp only [meas] at hm ⊢; rw [hg9', hsub]; omega

-- =============================================================================
-- 2. Allocating `$expr_instantiate1` (`spec_86`, 245 B) Completeness
-- =============================================================================

set_option maxRecDepth 8192 in
/-- **Real-Bytecode Allocating `$expr_instantiate1` (`spec_86`, 245 B) on `BVar (k + 1)`**:
    calls `$expr_mk_bvar k` (`spec_64`) under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
theorem expr_instantiate1_bvar_succ_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env)
    {body arg : UInt32} {k : Nat} (hkLt : k + 1 < 2 ^ 32)
    (hbV : S.f3.arena.exprValid body) (hbD : S.f3.arena.denoteExpr body = .bvar (k + 1))
    (hMkBv : ∃ bBv : FuncBody, Decode.decodeBody spec_64.rawBytes = some bBv ∧
      ∃ res : UInt32,
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [UInt32.ofNat (k + 1) - 1], g, m, []⟩) bBv.instrs
          (FuncPost (fun st' => st'.stack = [res] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
            ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
              S1.f3.arena.exprValid res ∧ S1.f3.arena.denoteExpr res = .bvar k))) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [body, arg], g, m, []⟩) exprInstantiate1Instrs
      (FuncPost (fun st' => ∃ res : UInt32, st'.stack = [res] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
          S1.f3.arena.exprValid res ∧
          S1.f3.arena.denoteExpr res = (S.f3.arena.denoteExpr body).instantiate1 (S.f3.arena.denoteExpr arg))) := by
  have h64 : allKernelEnv Generated.ExprSubst.FuncId.expr_mk_bvar = some { numParams := 1, numResults := 1, rawBytes := spec_64.rawBytes } := rfl
  have hbLt := S.f3.arena.expr_valid_lt body hbV; have hsz := S.f3.arena.mem_size; have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hns := S.f3.arena.expr_node_spec body hbV; rw [hbD] at hns; obtain ⟨htag, hidx⟩ := hns
  have hlbr := S.f3.arena.expr_lbr_sound body hbV; rw [hbD] at hlbr; dsimp [VExpr.looseBVarRange] at hlbr
  have hlbrNe0 : m.read32 (exprAddr body + 24) ≠ 0 := fun h0 => by rw [h0] at hlbr; simp at hlbr
  have hidxNe0 : m.read32 (exprAddr body + 4) ≠ 0 := fun h0 => by rw [h0] at hidx; simp at hidx
  have hidxEq : m.read32 (exprAddr body + 4) = UInt32.ofNat (k + 1) := by
    apply UInt32.toNat_inj.mp; rw [hidx]; simp [UInt32.toNat_ofNat]; omega
  obtain ⟨bBv, hDecBv, res, hBvTr⟩ := hMkBv
  rintro _ rfl; unfold exprInstantiate1Instrs FuncPost
  have hab := exprAddr_toNat body hbLt; have hmax : exprMaxEntries = 20971519 := rfl
  have h24n : (24 : UInt32).toNat = 24 := rfl; have h4n : (4 : UInt32).toNat = 4 := rfl
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; wasm_norm
  rw [show (109051904 : UInt32) + body <<< (5 &&& 31) = exprAddr body by rfl]; apply wp_localSet
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by omega); apply wp_i32Eqz
  apply wp_ifElse_false (by simp [beq_false_of_ne hlbrNe0, boolToU32]); apply wp_nil
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_i32Load0 (by omega); rw [htag]; apply wp_localSet
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
  apply wp_ifElse_true (by decide)
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by omega); apply wp_localSet
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
  apply wp_ifElse_false (by simp [beq_false_of_ne hidxNe0, boolToU32]); apply wp_nil
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; rw [hidxEq]
  apply wp_i32Const; apply wp_i32Sub
  refine wp_call h64 hDecBv (by rfl) (hBvTr _ rfl) ?_
  rintro st1 ⟨hstk1, B1, S1, hM1, hresV, hresD⟩; refine ⟨[res], by simp [hstk1, takeResults], ?_⟩
  apply wp_ret; refine ⟨Or.inr trivial, res, rfl, B1, S1, hM1, hresV, ?_⟩
  rw [hresD, hbD]; rfl

set_option maxRecDepth 8192 in
/-- **Real-Bytecode Allocating `$expr_instantiate1` (`spec_86`, 245 B) on `App f (BVar 0)`**:
    when `lbr(f) = 0`, substitutes `arg` for `BVar 0` and allocates `App f arg` via
    `$expr_mk_app` (`spec_70`) under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
theorem expr_instantiate1_app_alloc_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env)
    {body arg : UInt32} {fV : VExpr}
    (hbV : S.f3.arena.exprValid body) (hbD : S.f3.arena.denoteExpr body = .app fV (.bvar 0))
    (hfClosed : fV.looseBVarRange = 0)
    (hMkApp : ∃ bApp : FuncBody, Decode.decodeBody spec_70.rawBytes = some bApp ∧
      ∃ res : UInt32,
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [m.read32 (exprAddr body + 4), arg], g, m, []⟩) bApp.instrs
          (FuncPost (fun st' => st'.stack = [res] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
            ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
              S1.f3.arena.exprValid res ∧ S1.f3.arena.denoteExpr res = .app fV (S.f3.arena.denoteExpr arg)))) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [body, arg], g, m, []⟩) exprInstantiate1Instrs
      (FuncPost (fun st' => ∃ res : UInt32, st'.stack = [res] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
          S1.f3.arena.exprValid res ∧
          S1.f3.arena.denoteExpr res = (S.f3.arena.denoteExpr body).instantiate1 (S.f3.arena.denoteExpr arg))) := by
  have h70 : allKernelEnv Generated.ExprSubst.FuncId.expr_mk_app = some { numParams := 2, numResults := 1, rawBytes := spec_70.rawBytes } := rfl
  have hbLt := S.f3.arena.expr_valid_lt body hbV; have hsz := S.f3.arena.mem_size; have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hns := S.f3.arena.expr_node_spec body hbV; rw [hbD] at hns; obtain ⟨htag, hfV, hfD, haV, haD⟩ := hns
  have hlbrB := S.f3.arena.expr_lbr_sound body hbV; rw [hbD] at hlbrB; dsimp [VExpr.looseBVarRange] at hlbrB
  have hlbrBNe0 : m.read32 (exprAddr body + 24) ≠ 0 := fun h0 => by rw [h0, hfClosed] at hlbrB; simp at hlbrB
  have hlbrF := S.f3.arena.expr_lbr_sound _ hfV; rw [hfD, hfClosed] at hlbrF
  have hlbrFEq0 : m.read32 (exprAddr (m.read32 (exprAddr body + 4)) + 24) = 0 := UInt32.toNat_inj.mp hlbrF
  have hnsA := S.f3.arena.expr_node_spec _ haV; rw [haD] at hnsA; obtain ⟨htagA, hidxA⟩ := hnsA
  have hidxAEq0 : m.read32 (exprAddr (m.read32 (exprAddr body + 8)) + 4) = 0 := UInt32.toNat_inj.mp hidxA
  have hlbrA := S.f3.arena.expr_lbr_sound _ haV; rw [haD] at hlbrA; dsimp [VExpr.looseBVarRange] at hlbrA
  have hlbrANe0 : m.read32 (exprAddr (m.read32 (exprAddr body + 8)) + 24) ≠ 0 := fun h0 => by rw [h0] at hlbrA; simp at hlbrA
  have hfLt := S.f3.arena.expr_valid_lt _ hfV; have haLt := S.f3.arena.expr_valid_lt _ haV
  have hab := exprAddr_toNat body hbLt; have haf := exprAddr_toNat _ hfLt; have haa := exprAddr_toNat _ haLt
  have hmax : exprMaxEntries = 20971519 := rfl
  have h24n : (24 : UInt32).toNat = 24 := rfl; have h4n : (4 : UInt32).toNat = 4 := rfl; have h8n : (8 : UInt32).toNat = 8 := rfl
  have h06n : (0x06800000 : UInt32).toNat = 0x06800000 := rfl; have h064n : (0x06800004 : UInt32).toNat = 0x06800004 := rfl
  have h0618n : (0x06800018 : UInt32).toNat = 0x06800018 := rfl
  have h5s : (5 : UInt32) &&& 31 = 5 := by decide
  have hSh : ∀ x : UInt32, x.toNat < exprMaxEntries → (x <<< (5 : UInt32)).toNat = x.toNat * 32 := fun x hx => by
    rw [UInt32.toNat_shiftLeft]; have : (5 : UInt32).toNat % 32 = 5 := by decide
    rw [this, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
  have hShF := hSh _ hfLt; have hShA := hSh _ haLt
  have hEA : ∀ (x off : UInt32), x.toNat < exprMaxEntries → off.toNat ≤ 24 →
      (x <<< (5 : UInt32)) + ((0x06800000 : UInt32) + off) = exprAddr x + off := fun x off _ _ => by
    unfold exprAddr; rw [UInt32.add_comm (x <<< 5), UInt32.add_assoc, UInt32.add_comm off (x <<< 5), ← UInt32.add_assoc]
  obtain ⟨bApp, hDecApp, res, hAppTr⟩ := hMkApp
  rintro _ rfl; unfold exprInstantiate1Instrs FuncPost
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; wasm_norm
  rw [show (109051904 : UInt32) + body <<< (5 &&& 31) = exprAddr body by rfl]; apply wp_localSet
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by omega); apply wp_i32Eqz
  apply wp_ifElse_false (by simp [beq_false_of_ne hlbrBNe0, boolToU32]); apply wp_nil
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_i32Load0 (by omega); rw [htag]; apply wp_localSet
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
  apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_true (by decide)
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Load_add (by omega) (by omega); apply wp_localSet
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Load_add (by omega) (by omega); apply wp_localSet
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Shl; rw [h5s]; apply wp_localSet
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Shl; rw [h5s]; apply wp_localSet
  have hLbrF0 : m.read32 ((m.read32 (exprAddr body + 4) <<< 5) + 0x06800018) = 0 := by
    rw [show (0x06800018 : UInt32) = 0x06800000 + 24 from rfl, hEA _ 24 hfLt (by decide)]; exact hlbrFEq0
  have hTagA0 : m.read32 ((m.read32 (exprAddr body + 8) <<< 5) + 0x06800000) = 0 := by
    rw [show (0x06800000 : UInt32) = 0x06800000 + 0 from rfl, hEA _ 0 haLt (by decide), UInt32.add_zero]; exact htagA
  have hLbrANe0' : m.read32 ((m.read32 (exprAddr body + 8) <<< 5) + 0x06800018) ≠ 0 := by
    rw [show (0x06800018 : UInt32) = 0x06800000 + 24 from rfl, hEA _ 24 haLt (by decide)]; exact hlbrANe0
  have hIdxA0 : m.read32 ((m.read32 (exprAddr body + 8) <<< 5) + 0x06800004) = 0 := by
    rw [show (0x06800004 : UInt32) = 0x06800000 + 4 from rfl, hEA _ 4 haLt (by decide)]; exact hidxAEq0
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by omega); rw [hLbrF0]; apply wp_i32Eqz
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by omega); apply wp_i32Eqz; apply wp_i32Or
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by omega); apply wp_i32Eqz
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by omega); rw [hTagA0]; apply wp_i32Eqz; apply wp_i32Or; apply wp_i32And
  have hAndT : ((boolToU32 true ||| boolToU32 (m.read32 ((m.read32 (exprAddr body + 4) <<< 5) + 0x06800000) == 0)) &&&
      (boolToU32 (m.read32 ((m.read32 (exprAddr body + 8) <<< 5) + 0x06800018) == 0) ||| boolToU32 true) != 0) = true := by
    cases (m.read32 ((m.read32 (exprAddr body + 4) <<< 5) + 0x06800000) == 0) <;>
    cases (m.read32 ((m.read32 (exprAddr body + 8) <<< 5) + 0x06800018) == 0) <;> decide
  apply wp_ifElse_true hAndT
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by omega); rw [hLbrF0]
  apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by omega)
  apply wp_ifElse_true (by simp [bne_iff_ne, hLbrANe0'])
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by omega); rw [hIdxA0]; apply wp_localSet
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
  apply wp_ifElse_true (by decide)
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  apply wp_localSet; apply wp_nil; apply wp_nil
  apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call h70 hDecApp (by rfl) (hAppTr _ rfl) ?_
  rintro st1 ⟨hstk1, B1, S1, hM1, hresV, hresD⟩; refine ⟨[res], by simp [hstk1, takeResults], ?_⟩
  apply wp_ret; refine ⟨Or.inr trivial, res, rfl, B1, S1, hM1, hresV, ?_⟩
  rw [hresD, hbD]; unfold VExpr.instantiate1 VExpr.instantiate1At
  rw [VExpr.instantiate1At_of_lbr_le _ fV 0 (by omega)]; simp [VExpr.instantiate1At, VExpr.liftBVars_zero]

set_option maxRecDepth 8192 in
/-- **Real-Bytecode General `$expr_instantiate1` (`spec_86`, 245 B) `$expr_traverse` Fallback**:
    for any non-closed `body` (`lbr > 0`) with `tag ∉ {0, 4}` (e.g., `Lam`, `ForallE`, `LetE`),
    delegates to `$expr_traverse(body, 0, 1, arg, 0)` (`spec_84`) under `ArenaBudget` + `ArenaMono`. -/
theorem expr_instantiate1_traverse_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env)
    {body arg : UInt32}
    (hbV : S.f3.arena.exprValid body) (hlbrPos : m.read32 (exprAddr body + 24) ≠ 0)
    (ht0 : m.read32 (exprAddr body) ≠ 0) (ht4 : m.read32 (exprAddr body) ≠ 4)
    (hTrav : ∃ bT : FuncBody, Decode.decodeBody spec_84.rawBytes = some bT ∧
      ∃ res : UInt32,
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [body, 0, 1, arg, 0], g, m, []⟩) bT.instrs
          (FuncPost (fun st' => st'.stack = [res] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
            ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
              S1.f3.arena.exprValid res ∧
              S1.f3.arena.denoteExpr res = (S.f3.arena.denoteExpr body).instantiate1 (S.f3.arena.denoteExpr arg)))) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [body, arg], g, m, []⟩) exprInstantiate1Instrs
      (FuncPost (fun st' => ∃ res : UInt32, st'.stack = [res] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
          S1.f3.arena.exprValid res ∧
          S1.f3.arena.denoteExpr res = (S.f3.arena.denoteExpr body).instantiate1 (S.f3.arena.denoteExpr arg))) := by
  have h84 : allKernelEnv Generated.ExprSubst.FuncId.expr_traverse = some { numParams := 5, numResults := 1, rawBytes := spec_84.rawBytes } := rfl
  have hbLt := S.f3.arena.expr_valid_lt body hbV; have hsz := S.f3.arena.mem_size; have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hab := exprAddr_toNat body hbLt; have hmax : exprMaxEntries = 20971519 := rfl
  have h24n : (24 : UInt32).toNat = 24 := rfl
  obtain ⟨bT, hDecT, res, hTravTr⟩ := hTrav
  rintro _ rfl; unfold exprInstantiate1Instrs FuncPost
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; wasm_norm
  rw [show (109051904 : UInt32) + body <<< (5 &&& 31) = exprAddr body by rfl]; apply wp_localSet
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by omega); apply wp_i32Eqz
  apply wp_ifElse_false (by simp [beq_false_of_ne hlbrPos, boolToU32]); apply wp_nil
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_i32Load0 (by omega); apply wp_localSet
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
  apply wp_ifElse_false (by simp [beq_false_of_ne ht0, boolToU32]); apply wp_nil
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by simp [beq_false_of_ne ht4, boolToU32]); apply wp_nil
  apply wp_localGet; apply wp_i32Const; apply wp_i32Const; apply wp_localGet; apply wp_i32Const
  simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  refine wp_call h84 hDecT (by rfl) (hTravTr _ rfl) ?_
  rintro st1 ⟨hstk1, B1, S1, hM1, hresV, hresD⟩; refine ⟨[res], by simp [hstk1, takeResults], ?_⟩
  apply wp_nil; exact ⟨Or.inl rfl, res, rfl, B1, S1, hM1, hresV, hresD⟩

end Proofs.Completeness
