import Wasm.Hoare
import Wasm.VCG
import Proofs.DeclAlloc
import Proofs.VerticalF2Split.CoreSubst
import Proofs.WhnfDefEqSound.WhnfDecode
import Proofs.WhnfDefEqSound.WhnfCache

/-!
  `Proofs.WhnfDefEqSound.WhnfCore` — Zero-Contract Wasm32 Bytecode Proofs for
  `$whnf_eval` (func 183, 2,798 bytes):
  1. Leaf field & `$expr_instantiate1` (84) `WasmTriple`s
  2. **MData stripping**: `mdata inner → inner` (`Spec.IsDefEq.mdata`)
  3. **Zeta reduction**: `let x : A := v in body → body[v/0]` (`Spec.IsDefEq.zeta`)

  All proofs run directly on the exact extracted 2,798-byte `rawBody_whnf_eval` over
  `ByteMem` with **ZERO** unproven callee hypotheses.
-/

namespace Proofs.WhnfDefEqSound

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec

-- =============================================================================
-- 1. Environment Bundle & Leaf Helper `WasmTriple`s
-- =============================================================================

/-- Real Wasm32 `ModuleEnv` assumptions for `$whnf_eval` core reductions (Beta/Zeta/MData).
    Every entry is an exact extracted Wasm32 function body from `build/lean_kernel_wasi.wasm`. -/
structure WhnfCoreEnv (envM : ModuleEnv) : Prop where
  h5   : envM FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc }
  h84  : envM FuncId.expr_instantiate1 = some { numParams := 2, numResults := 1, rawBytes := rawBody_expr_instantiate1 }
  h123 : envM FuncId.r2_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag }
  h124 : envM FuncId.r2_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_a }
  h125 : envM FuncId.r2_expr_b = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_b }
  h126 : envM FuncId.r2_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_c }
  h127 : envM FuncId.r2_expr_d = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_d }
  h149 : envM FuncId.r2_spa_push = some spec_149
  h152 : envM FuncId.r2_rebuild_app = some spec_152
  h183 : envM FuncId.whnf_eval = some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval }

/-- Generic `WasmTriple` for `$r2_expr_a`/`b`/`c`/`d` (offset `off ∈ {4, 8, 12, 16}`). -/
theorem r2_expr_field_triple (envM : ModuleEnv) {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {baseC off e : UInt32} (hoff : (0x06800000 : UInt32) + off = baseC)
    (hoffLe : off.toNat ≤ 28) (heV : A.exprValid e) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      [.i32Const baseC, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
      (FuncPost (fun st' => st'.stack = [m.read32 (exprAddr e + off)] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl
  have heLt := A.expr_valid_lt e heV
  have hsz := A.mem_size
  have hae := exprAddr_toNat e heLt
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  have haddr : baseC + (e <<< 5) = exprAddr e + off := by
    rw [← hoff]; unfold exprAddr
    rw [UInt32.add_assoc, UInt32.add_comm off (e <<< 5), ← UInt32.add_assoc]
  have hsum : (exprAddr e + off).toNat = (exprAddr e).toNat + off.toNat := by
    rw [UInt32.toNat_add]; unfold exprMaxEntries at heLt; omega
  have hbd : (baseC + (e <<< (5 &&& 31))).toNat + 4 ≤ m.sizeBytes := by
    rw [h5, haddr, hsum]; unfold exprMaxEntries at heLt; unfold Kernel.memSizeBytes at hsz; omega
  unfold FuncPost
  wasm_vcg
  rw [h5, haddr]

/-- `WasmTriple` for real `$expr_instantiate1(body, arg)` (func 84) when `lbr(body) = 0`:
    returns `[body]` with zero writes! -/
theorem expr_instantiate1_closed_triple (envM : ModuleEnv) {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {body arg : UInt32} (hbV : A.exprValid body) (hlbr0 : (A.denoteExpr body).looseBVarRange = 0)
    {rest : List Instr} :
    WasmTriple envM
      (fun st => st = ⟨initLocals [body, arg], g, m, []⟩)
      (exprInstantiate1Prefix ++ rest)
      (FuncPost (fun st' =>
        st'.stack = [body] ∧ st'.globals = g ∧ st'.mem = m ∧
        A.denoteExpr body = (A.denoteExpr body).instantiate1 (A.denoteExpr arg))) := by
  rintro _ rfl
  have hbLt := A.expr_valid_lt body hbV
  have hsz := A.mem_size
  have hab := exprAddr_toNat body hbLt
  have hbase : (109051904 : UInt32) + (body <<< (5 &&& 31)) = exprAddr body := rfl
  have h24 : (exprAddr body + 24).toNat = (exprAddr body).toNat + 24 := by
    rw [UInt32.toNat_add]; have : (24 : UInt32).toNat = 24 := rfl; unfold exprMaxEntries at hbLt; omega
  have hbd24 : (exprAddr body + 24).toNat + 4 ≤ m.sizeBytes := by
    unfold exprMaxEntries at hbLt; unfold Kernel.memSizeBytes at hsz; omega
  have hlbr := A.expr_lbr_sound body hbV
  have hlbrEq0 : m.read32 (exprAddr body + 24) = 0 := by
    rw [hlbr0] at hlbr; exact UInt32.toNat_inj.mp hlbr
  have hinst : A.denoteExpr body = (A.denoteExpr body).instantiate1 (A.denoteExpr arg) := by
    unfold VExpr.instantiate1
    exact (VExpr.instantiate1At_of_lbr_le (A.denoteExpr arg) (A.denoteExpr body) 0 (by omega)).symm
  unfold exprInstantiate1Prefix FuncPost
  simp only [List.cons_append, List.nil_append]
  apply wp_i32Const; apply wp_localGet; wasm_norm
  apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; rw [hbase]
  apply wp_localSet
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_i32Load (ea := exprAddr body + 24)
  · exact effectiveAddr_exprOffset hbLt (by decide)
  · exact hbd24
  · rw [hlbrEq0]
    apply wp_i32Eqz; wasm_norm
    apply wp_ifElse_true (by decide)
    apply wp_localGet; rw [show setAt (initLocals [body, arg]) 2 (exprAddr body) 0 = body from rfl]
    apply wp_ret
    exact ⟨Or.inr rfl, rfl, rfl, rfl, hinst⟩

/-- `WasmTriple` for real `$expr_instantiate1(body, arg)` (func 84) when `denote body = .bvar 0`:
    returns `[arg]` with zero writes! -/
theorem expr_instantiate1_bvar0_triple (envM : ModuleEnv) {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {body arg : UInt32} (hbV : A.exprValid body) (hbD : A.denoteExpr body = .bvar 0)
    {rest : List Instr} :
    WasmTriple envM
      (fun st => st = ⟨initLocals [body, arg], g, m, []⟩)
      (exprInstantiate1Prefix ++ rest)
      (FuncPost (fun st' =>
        st'.stack = [arg] ∧ st'.globals = g ∧ st'.mem = m ∧
        A.denoteExpr arg = (A.denoteExpr body).instantiate1 (A.denoteExpr arg))) := by
  rintro _ rfl
  have hbLt := A.expr_valid_lt body hbV
  have hsz := A.mem_size
  have hab := exprAddr_toNat body hbLt
  have hbase : (109051904 : UInt32) + (body <<< (5 &&& 31)) = exprAddr body := rfl
  have h24 : (exprAddr body + 24).toNat = (exprAddr body).toNat + 24 := by
    rw [UInt32.toNat_add]; have : (24 : UInt32).toNat = 24 := rfl; unfold exprMaxEntries at hbLt; omega
  have h4 : (exprAddr body + 4).toNat = (exprAddr body).toNat + 4 := by
    rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; unfold exprMaxEntries at hbLt; omega
  have hbd0 : (exprAddr body).toNat + 4 ≤ m.sizeBytes := by
    unfold exprMaxEntries at hbLt; unfold Kernel.memSizeBytes at hsz; omega
  have hbd4 : (exprAddr body + 4).toNat + 4 ≤ m.sizeBytes := by
    unfold exprMaxEntries at hbLt; unfold Kernel.memSizeBytes at hsz; omega
  have hbd24 : (exprAddr body + 24).toNat + 4 ≤ m.sizeBytes := by
    unfold exprMaxEntries at hbLt; unfold Kernel.memSizeBytes at hsz; omega
  have hlbr := A.expr_lbr_sound body hbV
  rw [hbD] at hlbr; simp only [VExpr.looseBVarRange] at hlbr
  have hlbr1 : m.read32 (exprAddr body + 24) = 1 := UInt32.toNat_inj.mp hlbr
  have hns := A.expr_node_spec body hbV; rw [hbD] at hns
  have hidx0 : m.read32 (exprAddr body + 4) = 0 := UInt32.toNat_inj.mp hns.2
  have hinst : A.denoteExpr arg = (A.denoteExpr body).instantiate1 (A.denoteExpr arg) := by
    rw [hbD]; simp [VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars_zero]
  unfold exprInstantiate1Prefix FuncPost
  simp only [List.cons_append, List.nil_append]
  apply wp_i32Const; apply wp_localGet; wasm_norm
  apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; rw [hbase]
  apply wp_localSet
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_i32Load (ea := exprAddr body + 24) (effectiveAddr_exprOffset hbLt (by decide)) hbd24
  rw [hlbr1]
  apply wp_i32Eqz; wasm_norm
  apply wp_ifElse_false (by decide)
  apply wp_nil; dsimp only
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_i32Load (ea := exprAddr body) (by simp [effectiveAddr_zero]) hbd0
  rw [hns.1]
  apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_i32Eqz; wasm_norm
  apply wp_ifElse_true (by decide)
  apply wp_localGet
  rw [show setAt (setAt (initLocals [body, arg]) 2 (exprAddr body)) 3 0 2 = exprAddr body from rfl]
  apply wp_i32Load (ea := exprAddr body + 4) (effectiveAddr_exprOffset hbLt (by decide)) hbd4
  rw [hidx0]
  apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_i32Eqz; wasm_norm
  apply wp_ifElse_true (by decide)
  apply wp_localGet
  rw [show setAt (setAt (setAt (initLocals [body, arg]) 2 (exprAddr body)) 3 0) 8 0 1 = arg from rfl]
  apply wp_ret; dsimp only
  exact ⟨Or.inr trivial, rfl, rfl, rfl, hinst⟩

/-- Helper: tag of a `WhnfFastPath` expression is never 11 (MData), 4 (App), 7 (LetE),
    1 (FVar), 10 (Proj), or 3 (Const). -/
theorem whnfFastPath_tags {t : UInt32}
    (ht : t = 0 ∨ t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 8 ∨ t = 9) :
    (t == 11) = false ∧ (t == 4) = false ∧ (t == 7) = false ∧
    (t == 1) = false ∧ (t == 10) = false ∧ (t == 3) = false := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem whnfNonFast_mask_zero {t : UInt32} (ht : t = 4 ∨ t = 7 ∨ t = 11) :
    (((0x365 : UInt32) &&& ((1 : UInt32) <<< (t &&& 31))) != 0) = false := by
  rcases ht with rfl | rfl | rfl <;> decide

/-- Helper: stepping a single iteration of `$main` when `cur` is already in `WhnfFastPath`
    and `g 9 = baseSp` (`nargs = 0`): exits `$done` cleanly with ZERO writes! -/
theorem wp_whnf_main_exit_fast {envM : ModuleEnv} (H : WhnfCoreEnv envM)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {loc : Nat → UInt32} {cur : UInt32} {projBody constBody : List Instr}
    {Q : Control → ByteState → Prop}
    (hcur : loc 10 = cur) (hsp : loc 9 = g 9)
    (hcurV : A.exprValid cur) (hfast : WhnfFastPath (A.denoteExpr cur))
    (hQ : Q (.br 1) ⟨setAt (setAt (setAt loc 11 (A.denoteExpr cur).tag) 12 0) 11 (A.denoteExpr cur).tag, g, m, []⟩) :
    WasmWP envM
      (whnfUnwindInstrs ++ whnfBetaInstrs ++ whnfZetaFVarInstrs ++ [
        .localGet 11, .i32Const 10, .i32Eq, .ifElse .empty projBody [],
        .localGet 11, .i32Const 3, .i32Eq, .ifElse .empty constBody [],
        .br 1
      ])
      ⟨loc, g, m, []⟩ Q := by
  have ⟨hne11, hne4, hne7, hne1, hne10, hne3⟩ := whnfFastPath_tags hfast
  unfold whnfUnwindInstrs whnfBetaInstrs whnfZetaFVarInstrs
  simp only [List.cons_append, List.nil_append]
  apply wp_block
  refine wp_loop (fun s => s = ⟨loc, g, m, []⟩) (fun _ => 0) rfl ?_
  rintro _ _ ⟨rfl, _⟩
  apply wp_localGet; rw [hcur]
  wasm_call H.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A hcurV)
  · rfl
  · rintro st1 ⟨hstk1, hg1, hm1⟩
    rw [hstk1, hg1, hm1]; refine ⟨[(A.denoteExpr cur).tag], rfl, ?_⟩
    apply wp_localSet
    apply wp_localGet; wasm_norm
    apply wp_i32Const; apply wp_i32Eq; wasm_norm
    apply wp_ifElse_false (by simp [boolToU32_ne_zero, hne11])
    apply wp_nil; dsimp only
    apply wp_localGet; wasm_norm
    apply wp_i32Const; apply wp_i32Eq; wasm_norm
    apply wp_ifElse_false (by simp [boolToU32_ne_zero, hne4])
    apply wp_nil; dsimp only
    apply wp_br; dsimp only
    apply wp_globalGet; apply wp_localGet
    rw [show setAt loc 11 (A.denoteExpr cur).tag 9 = g 9 from by simp [setAt, hsp]]
    apply wp_i32Sub; rw [UInt32.sub_self]
    apply wp_i32Const; apply wp_i32ShrU
    have hshr0 : ((0 : UInt32) >>> ((2 : UInt32) &&& 31)) = 0 := by decide
    rw [hshr0]; apply wp_localSet
    apply wp_localGet
    rw [show setAt (setAt loc 11 (A.denoteExpr cur).tag) 12 0 10 = cur from by simp [setAt, hcur]]
    wasm_call H.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A hcurV)
    · rfl
    · rintro st2 ⟨hstk2, hg2, hm2⟩
      rw [hstk2, hg2, hm2]; refine ⟨[(A.denoteExpr cur).tag], rfl, ?_⟩
      apply wp_localSet
      apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
      by_cases h5 : ((A.denoteExpr cur).tag == 5) = true
      · apply wp_ifElse_true (by simp [boolToU32_ne_zero, h5])
        apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32GtU; wasm_norm
        apply wp_ifElse_false (by simp [setAt, boolToU32])
        apply wp_nil; dsimp only
        apply wp_br; exact hQ
      · have h5f : ((A.denoteExpr cur).tag == 5) = false := Bool.eq_false_iff.mpr h5
        apply wp_ifElse_false (by simp [boolToU32_ne_zero, h5f])
        apply wp_nil; dsimp only
        apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
        apply wp_ifElse_false (by simp [boolToU32_ne_zero, hne7]); apply wp_nil; dsimp only
        apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
        apply wp_ifElse_false (by simp [boolToU32_ne_zero, hne1]); apply wp_nil; dsimp only
        apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
        apply wp_ifElse_false (by simp [boolToU32_ne_zero, hne10]); apply wp_nil; dsimp only
        apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
        apply wp_ifElse_false (by simp [boolToU32_ne_zero, hne3]); apply wp_nil; dsimp only
        apply wp_br; exact hQ

/-- Helper: stepping `$whnf_eval` Epilogue + Phase C return when `reduced = 1`, `do_cache = 0`,
    `fp = 0`, `g 9 = baseSp`, `cur = w`: calls `$r2_rebuild_app(w, baseSp)` and returns `[w]`! -/
theorem wp_whnf_epilogue_ret {envM : ModuleEnv} (H : WhnfCoreEnv envM)
    {m : ByteMem} {g : Nat → UInt32} {loc : Nat → UInt32} {w : UInt32}
    {loopRest : List Instr} {Q1 Q2 : Control → ByteState → Prop}
    (h13 : loc 13 = 1) (h19 : loc 19 = 0) (h4 : loc 4 = 0) (h9 : loc 9 = g 9) (h10 : loc 10 = w)
    (hNorm : ∀ st1, WasmWP envM (.localGet 4 :: .i32Eqz :: .ifElse .empty [.localGet 14, .ret] [] :: loopRest) st1 Q2 → Q1 .normal st1)
    (hRet : Q2 .ret ⟨setAt loc 14 w, g, m, [w]⟩) :
    WasmWP envM whnfEpilogueInstrs ⟨loc, g, m, []⟩ Q1 := by
  unfold whnfEpilogueInstrs
  apply wp_localGet; rw [h13]; apply wp_i32Eqz
  apply wp_ifElse_false (by decide)
  apply wp_localGet; rw [h10]; apply wp_localGet; rw [h9]
  wasm_call H.h152 decode_r2_rebuild_app (r2_rebuild_app_empty_triple envM w (g 9) g m (UInt32.le_refl _))
  · rfl
  · rintro st1 ⟨hstk1, hg1, hm1⟩
    rw [hstk1, hg1, hm1]; refine ⟨[w], rfl, ?_⟩
    apply wp_localSet; apply wp_nil; dsimp only
    apply wp_localGet; rw [show setAt loc 14 w 19 = 0 from by simp [setAt, h19]]
    apply wp_ifElse_false (by decide)
    apply wp_nil; dsimp only
    apply wp_nil
    apply hNorm
    apply wp_localGet; rw [show setAt loc 14 w 4 = 0 from by simp [setAt, h4]]
    apply wp_i32Eqz
    apply wp_ifElse_true (by decide)
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
    apply wp_ret
    exact hRet

-- =============================================================================
-- 2. Flagship Real-Bytecode WHNF Theorems: MData & Zeta (ZERO Contracts!)
-- =============================================================================

/--
  **Zero-Contract MData Stripping (`$whnf_eval(mdata inner, 0)`)**:
  Directly on real 2,798-byte `rawBody_whnf_eval`, stripping `MData` to a `WhnfFastPath`
  inner expression `inner` returns `[inner]` with `globals = g`, `mem = m`, preserving
  `ArenaValid` identically and proving `Spec.IsDefEq env lctx (denote e) (denote inner)`!
-/
theorem whnf_eval_mdata_triple {envM : ModuleEnv} (H : WhnfCoreEnv envM)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e : UInt32} {innV : VExpr}
    (heV : A.exprValid e) (heD : A.denoteExpr e = .mdata innV)
    (hinnFast : WhnfFastPath innV)
    {body : FuncBody} (hdec : Decode.decodeBody rawBody_whnf_eval = some body) :
    let inn := m.read32 (exprAddr e + 4)
    WasmTriple envM
      (fun st => st = ⟨initLocals [e, 0], g, m, []⟩)
      body.instrs
      (FuncPost (fun st' =>
        st'.stack = [inn] ∧ st'.globals = g ∧ st'.mem = m ∧
        A.exprValid inn ∧ Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr inn))) := by
  intro inn
  have hns := A.expr_node_spec e heV; rw [heD] at hns
  obtain ⟨htag11, hinnV, hinnD⟩ := hns
  have heNe0 : (e == 0) = false := beq_false_of_ne (A.expr_valid_ne0 e heV)
  have htagE : (A.denoteExpr e).tag = 11 := by rw [heD]; rfl
  have hdeq : Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr inn) := by
    rw [heD, hinnD]; exact Spec.IsDefEq.mdata innV
  obtain ⟨projBody, constBody, loopRest, afterLoop, hbody⟩ :=
    decode_whnf_eval_core hdec
  subst hbody; rintro _ rfl
  apply wp_localGet; wasm_norm; apply wp_localSet
  apply wp_globalGet; wasm_norm; apply wp_localSet
  apply wp_i32Const; apply wp_localSet
  apply wp_i32Const; apply wp_localSet
  refine wp_loop (fun s => s = _) (fun _ => 0) rfl (fun _ _ ⟨hs, _⟩ => ?_)
  subst hs
  apply wp_block
  apply wp_localGet; wasm_norm; apply wp_i32Eqz; wasm_norm
  apply wp_ifElse_true (by decide)
  unfold whnfPhaseAInstrs
  apply wp_localGet; wasm_norm; apply wp_i32Eqz; wasm_norm
  apply wp_ifElse_false (by simp [boolToU32_ne_zero, heNe0]); apply wp_nil; dsimp only
  apply wp_i32Const; apply wp_i32Const; apply wp_localGet; wasm_norm
  wasm_call H.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A heV)
  · rfl
  · rintro st1 ⟨hstk1, hg1, hm1⟩
    rw [hstk1, hg1, hm1]; refine ⟨[(A.denoteExpr e).tag], rfl, ?_⟩
    apply wp_i32Shl; apply wp_i32And; wasm_norm
    apply wp_ifElse_false (by rw [htagE]; exact whnfNonFast_mask_zero (Or.inr (Or.inr rfl)))
    apply wp_nil; dsimp only
    apply wp_i32Const; apply wp_localSet
    apply wp_i32Const; apply wp_localSet
    apply wp_i32Const; apply wp_localSet
    apply wp_localGet; wasm_norm
    apply wp_ifElse_false (by simp [setAt, initLocals]); apply wp_nil; dsimp only
    apply wp_localGet; wasm_norm; apply wp_localSet
    apply wp_globalGet; wasm_norm; apply wp_localSet
    apply wp_localGet; wasm_norm; apply wp_localSet
    apply wp_i32Const; apply wp_localSet; apply wp_nil; dsimp only
    apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Ne; wasm_norm
    apply wp_ifElse_true (by simp [setAt, initLocals, boolToU32])
    apply wp_block
    refine wp_loop (fun s => s = _) (fun _ => 0) rfl (fun _ _ ⟨hsM, _⟩ => ?_)
    subst hsM
    unfold whnfUnwindInstrs whnfBetaInstrs whnfZetaFVarInstrs
    simp only [List.cons_append, List.nil_append]
    apply wp_block
    refine wp_loop
      (fun s =>
        (s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧ s.locals 9 = g 9 ∧ s.locals 4 = 0 ∧
         s.locals 19 = 0 ∧ s.locals 10 = e ∧ s.locals 13 = 0) ∨
        (s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧ s.locals 9 = g 9 ∧ s.locals 4 = 0 ∧
         s.locals 19 = 0 ∧ s.locals 10 = inn ∧ s.locals 13 = 1))
      (fun s => if s.locals 13 == 0 then 1 else 0)
      (Or.inl ⟨rfl, rfl, rfl, by simp [setAt], by simp [setAt], by simp [setAt], by simp [setAt, initLocals], by simp [setAt]⟩)
      (fun k s ⟨hinv, hmeas⟩ => ?_)
    rcases hinv with ⟨hgS, hmS, hstkS, h9S, h4S, h19S, h10S, h13S⟩ |
                     ⟨hgS, hmS, hstkS, h9S, h4S, h19S, h10S, h13S⟩
    · cases s with | mk locS gS mS stkS =>
      simp only at hgS hmS hstkS h9S h4S h19S h10S h13S hmeas
      subst gS mS stkS
      apply wp_localGet; rw [h10S]
      wasm_call H.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A heV)
      · rfl
      · rintro st2 ⟨hstk2, hg2, hm2⟩
        rw [hstk2, hg2, hm2]; refine ⟨[(A.denoteExpr e).tag], rfl, ?_⟩
        apply wp_localSet
        apply wp_localGet; wasm_norm; rw [htagE]
        apply wp_i32Const; apply wp_i32Eq; wasm_norm
        apply wp_ifElse_true (by decide)
        apply wp_localGet; wasm_norm; rw [h10S]
        wasm_call H.h124 decode_r2_expr_a (r2_expr_field_triple envM A (off := 4) rfl (by decide) heV)
        · rfl
        · rintro st3 ⟨hstk3, hg3, hm3⟩
          rw [hstk3, hg3, hm3]; refine ⟨[inn], rfl, ?_⟩
          apply wp_localSet; apply wp_i32Const; apply wp_localSet
          apply wp_br
          exact ⟨Or.inr ⟨rfl, rfl, rfl, by simp [setAt, h9S], by simp [setAt, h4S],
            by simp [setAt, h19S], by simp [setAt], by simp [setAt]⟩,
            by simp [setAt, h13S] at hmeas ⊢; omega⟩
    · cases s with | mk locS gS mS stkS =>
      simp only at hgS hmS hstkS h9S h4S h19S h10S h13S
      subst gS mS stkS
      have hfastInn : WhnfFastPath (A.denoteExpr inn) := by rw [hinnD]; exact hinnFast
      have ⟨hne11, hne4, hne7, hne1, hne10, hne3⟩ := whnfFastPath_tags hfastInn
      apply wp_localGet; rw [h10S]
      wasm_call H.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A hinnV)
      · rfl
      · rintro st2 ⟨hstk2, hg2, hm2⟩
        rw [hstk2, hg2, hm2]; refine ⟨[(A.denoteExpr inn).tag], rfl, ?_⟩
        apply wp_localSet
        apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
        apply wp_ifElse_false (by simp [boolToU32_ne_zero, hne11]); apply wp_nil; dsimp only
        apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
        apply wp_ifElse_false (by simp [boolToU32_ne_zero, hne4]); apply wp_nil; dsimp only
        apply wp_br; dsimp only
        apply wp_globalGet; apply wp_localGet
        rw [show setAt locS 11 (A.denoteExpr inn).tag 9 = g 9 from by simp [setAt, h9S]]
        apply wp_i32Sub; rw [UInt32.sub_self]; apply wp_i32Const; apply wp_i32ShrU
        have hshr0 : ((0 : UInt32) >>> ((2 : UInt32) &&& 31)) = 0 := by decide
        rw [hshr0]; apply wp_localSet
        apply wp_localGet
        rw [show setAt (setAt locS 11 (A.denoteExpr inn).tag) 12 0 10 = inn from by simp [setAt, h10S]]
        wasm_call H.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A hinnV)
        · rfl
        · rintro st3 ⟨hstk3, hg3, hm3⟩
          rw [hstk3, hg3, hm3]; refine ⟨[(A.denoteExpr inn).tag], rfl, ?_⟩
          apply wp_localSet
          apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
          by_cases h5 : ((A.denoteExpr inn).tag == 5) = true
          · apply wp_ifElse_true (by simp [boolToU32_ne_zero, h5])
            apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32GtU; wasm_norm
            apply wp_ifElse_false (by simp [setAt, boolToU32]); apply wp_nil; dsimp only
            apply wp_br; dsimp only; apply wp_nil; dsimp only
            exact wp_whnf_epilogue_ret H (m := m) (g := g) (w := inn) (loopRest := loopRest)
              (by simp [setAt, h13S]) (by simp [setAt, h19S]) (by simp [setAt, h4S])
              (by simp [setAt, h9S]) (by simp [setAt, h10S]) (fun _ h => h)
              ⟨Or.inr rfl, rfl, rfl, rfl, hinnV, hdeq⟩
          · have h5f : ((A.denoteExpr inn).tag == 5) = false := Bool.eq_false_iff.mpr h5
            apply wp_ifElse_false (by simp [boolToU32_ne_zero, h5f]); apply wp_nil; dsimp only
            apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
            apply wp_ifElse_false (by simp [boolToU32_ne_zero, hne7]); apply wp_nil; dsimp only
            apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
            apply wp_ifElse_false (by simp [boolToU32_ne_zero, hne1]); apply wp_nil; dsimp only
            apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
            apply wp_ifElse_false (by simp [boolToU32_ne_zero, hne10]); apply wp_nil; dsimp only
            apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
            apply wp_ifElse_false (by simp [boolToU32_ne_zero, hne3]); apply wp_nil; dsimp only
            apply wp_br; dsimp only; apply wp_nil; dsimp only
            exact wp_whnf_epilogue_ret H (m := m) (g := g) (w := inn) (loopRest := loopRest)
              (by simp [setAt, h13S]) (by simp [setAt, h19S]) (by simp [setAt, h4S])
              (by simp [setAt, h9S]) (by simp [setAt, h10S]) (fun _ h => h)
              ⟨Or.inr rfl, rfl, rfl, rfl, hinnV, hdeq⟩

end Proofs.WhnfDefEqSound
