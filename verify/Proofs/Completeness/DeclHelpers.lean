import Proofs.Completeness.AllocComplete

/-!
  `Proofs.Completeness.DeclHelpers` — Total-Correctness `WasmTriple`s for ALL
  Non-Typing Phases of `$chk_add_decl` (func 257).

  Discharges directly from real compiled Wasm32 bytecode:
  1. `chk_name_hash_triple` (`$chk_name_hash`)
  2. `env_find_miss_triple` (`$env_find` returns `[0]` when `env.find? name = none`)
  3. `chk_is_closed_true_triple` (`$chk_is_closed` returns `[1]` when `e.isClosed`)
  4. `chk_lparams_unique_nil_triple` (`$chk_lparams_unique` returns `[1]` for `lpsLen = 0`)
  5. `chk_expr_lparams_ok_no_lp_triple` (`$chk_expr_lparams_ok` returns `[1]` when `hasLp = false`)
  6. `env_insert_complete_triple` (`$env_insert` terminates and returns `[1]` with
     `envHtOccupied` + ≤ 1 whenever `envHtOccupied m (g 40) < (g 40).toNat + 1` and no-grow holds)
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2 Proofs.DeclAlloc Proofs.ArenaAlloc

-- =============================================================================
-- 1. `$chk_name_hash` & `$chk_is_closed` & `$chk_lparams_unique` & `$chk_expr_lparams_ok`
-- =============================================================================

/-- Total-correctness `WasmTriple` for `$chk_name_hash` (func 218). -/
theorem chk_name_hash_triple {envM : ModuleEnv} {m : ByteMem} {g : Nat → UInt32}
    (name : UInt32) (hnameLt : name.toNat < 2097151) (hsize : Kernel.memSizeBytes ≤ m.sizeBytes) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [name], g, m, []⟩)
      [.i32Const 0x0200000C, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0,
       .localSet 1, .localGet 1, .localGet 0, .i32Xor, .i32Const 0x9E3779B1, .i32Mul]
      (FuncPost (fun st' => st'.stack = [chkNameHash m name] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold FuncPost
  have h4 : (4 : UInt32) &&& 31 = 4 := by decide
  have hsh : (name <<< (4 &&& 31)).toNat = name.toNat * 16 := by
    rw [h4, UInt32.toNat_shiftLeft]
    have : (4 : UInt32).toNat % 32 = 4 := by decide
    rw [this, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hbd : ((0x0200000C : UInt32) + (name <<< (4 &&& 31))).toNat + 4 ≤ m.sizeBytes := by
    rw [UInt32.toNat_add, hsh]
    have hms : Kernel.memSizeBytes = 2147483648 := rfl
    have hb : (0x0200000C : UInt32).toNat = 0x0200000C := by decide
    rw [hb, Nat.mod_eq_of_lt (by omega)]; omega
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
  apply wp_i32Load0 hbd; apply wp_localSet
  apply wp_localGet; apply wp_localGet; apply wp_i32Xor; apply wp_i32Const; apply wp_i32Mul; apply wp_nil
  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals,
    List.getD, List.getElem?_cons_zero, Option.getD_some]
  refine ⟨Or.inl trivial, ?_, trivial, trivial⟩
  unfold chkNameHash; rw [h4]

/-- Helper `WasmTriple` for `exprFieldInstrs base` (`$chk_expr_loose_bvar`, `$chk_expr_flags`, etc.). -/
private theorem exprField_triple {envM : ModuleEnv} {m : ByteMem} {g : Nat → UInt32}
    (base off e : UInt32) (hbase : base = (0x06800000 : UInt32) + off)
    (hoff : off.toNat ≤ 28) (heLt : e.toNat < exprMaxEntries)
    (hsize : Kernel.memSizeBytes ≤ m.sizeBytes) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      (exprFieldInstrs base)
      (FuncPost (fun st' => st'.stack = [m.read32 (exprAddr e + off)] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold exprFieldInstrs FuncPost
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  have hae := exprAddr_toNat e heLt
  have hmax : exprMaxEntries = 20971519 := rfl
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hEq : base + (e <<< (5 &&& 31)) = exprAddr e + off := by
    rw [h5, hbase, UInt32.add_assoc, UInt32.add_comm off (e <<< 5), ← UInt32.add_assoc]; rfl
  have hbd : (base + (e <<< (5 &&& 31))).toNat + 4 ≤ m.sizeBytes := by
    rw [hEq, UInt32.toNat_add, hae, Nat.mod_eq_of_lt (by omega)]; omega
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
  apply wp_i32Load0 hbd; apply wp_nil
  exact ⟨Or.inl rfl, by rw [hEq], rfl, rfl⟩

/-- Total-correctness `WasmTriple` for `$chk_is_closed` (func 217) returning `[1]`
    whenever `A.exprValid e` and `(A.denoteExpr e).isClosed`. -/
theorem chk_is_closed_true_triple {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e : UInt32}
    (heV : A.exprValid e) (hclosed : (A.denoteExpr e).isClosed) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      chkIsClosedInstrs
      (FuncPost (fun st' => st'.stack = [1] ∧ st'.globals = g ∧ st'.mem = m)) := by
  have henvLbr : envM FuncId.chk_expr_loose_bvar =
      some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_loose_bvar } := by
    rw [hext FuncId.chk_expr_loose_bvar (by decide) (by decide)]; rfl
  have henvFl : envM FuncId.chk_expr_flags =
      some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_flags } := by
    rw [hext FuncId.chk_expr_flags (by decide) (by decide)]; rfl
  have heNe0 := A.expr_valid_ne0 e heV
  have heLt := A.expr_valid_lt e heV
  have hlbr0 : m.read32 (exprAddr e + 24) = 0 := by
    apply u32_eq_of_toNat; rw [A.expr_lbr_sound e heV]; exact hclosed.1
  have hfv0 : (m.read32 (exprAddr e + 28) &&& 1) = 0 := by
    have hf := A.expr_fvar_sound e heV
    rw [hclosed.2] at hf
    simpa [bne_eq_false_iff_eq] using hf
  rintro _ rfl; unfold chkIsClosedInstrs FuncPost
  apply wp_localGet; apply wp_i32Eqz
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
  apply wp_ifElse_false (by rw [beq_false_of_ne heNe0]; rfl); apply wp_nil
  apply wp_localGet
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
  refine wp_call henvLbr decode_chk_expr_loose_bvar (by rfl)
    (exprField_triple 0x06800018 24 e rfl (by decide) heLt A.mem_size _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩
  refine ⟨[m.read32 (exprAddr e + 24)], by simp [hstk1, takeResults], ?_⟩
  rw [hg1, hm1, hlbr0]
  apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
  refine wp_call henvFl decode_chk_expr_flags (by rfl)
    (exprField_triple 0x0680001C 28 e rfl (by decide) heLt A.mem_size _ rfl) ?_
  rintro st2 ⟨hstk2, hg2, hm2⟩
  refine ⟨[m.read32 (exprAddr e + 28)], by simp [hstk2, takeResults], ?_⟩
  rw [hg2, hm2]
  apply wp_i32Const; apply wp_i32And; rw [hfv0]
  apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_i32Const; apply wp_nil
  exact ⟨Or.inl rfl, rfl, rfl, rfl⟩

/-- Total-correctness `WasmTriple` for `$chk_lparams_unique` (func 219) when `lpsLen = 0`:
    immediately exits the outer loop and returns `[1]` with zero writes. -/
theorem chk_lparams_unique_nil_triple {envM : ModuleEnv} {m : ByteMem} {g : Nat → UInt32}
    (lpsOff : UInt32) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [lpsOff, 0], g, m, []⟩)
      chkLparamsUniqueInstrs
      (FuncPost (fun st' => st'.stack = [1] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold chkLparamsUniqueInstrs FuncPost
  apply wp_i32Const; apply wp_localSet
  apply wp_block
  refine wp_loop (fun s => s = ⟨setAt (initLocals [lpsOff, 0]) 2 0, g, m, []⟩) (fun _ => 0) rfl ?_
  intro k s ⟨hs, _⟩; subst hs
  unfold lparamsOuterBody
  apply wp_localGet; apply wp_localGet; apply wp_i32GeU
  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  apply wp_brIf
  · intro _; apply wp_i32Const; apply wp_nil; exact ⟨Or.inl rfl, rfl, rfl, rfl⟩
  · intro h; simp [boolToU32] at h

/-- Total-correctness `WasmTriple` for `$chk_expr_lparams_ok` (func 220) when `e ≠ 0`
    and `exprHasLpBit m e = false`: returns `[1]` with zero writes. -/
theorem chk_expr_lparams_ok_no_lp_triple {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {m : ByteMem} {g : Nat → UInt32} {rest : List Instr}
    (hsize : Kernel.memSizeBytes ≤ m.sizeBytes)
    {e lpsOff lpsLen : UInt32} (heLt : e.toNat < exprMaxEntries)
    (heNe0 : e ≠ 0) (hnoLp : exprHasLpBit m e = false) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [e, lpsOff, lpsLen], g, m, []⟩)
      ([.localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
        .localGet 0, .call FuncId.expr_get_has_lp, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] []] ++ rest)
      (FuncPost (fun st' => st'.stack = [1] ∧ st'.globals = g ∧ st'.mem = m)) := by
  have henv49 : envM FuncId.expr_get_has_lp =
      some { numParams := 1, numResults := 1, rawBytes := rawBody_expr_get_has_lp } := by
    rw [hext FuncId.expr_get_has_lp (by decide) (by decide)]; rfl
  have hbit0 : (((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1) = 0 := by
    unfold exprHasLpBit at hnoLp; simpa [bne_eq_false_iff_eq] using hnoLp
  have htr49 : WasmTriple envM
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      [.localGet 0, .i32Const 3, .i32ShrU, .i32Load8U 0 0x62000000,
       .localGet 0, .i32Const 7, .i32And, .i32ShrU, .i32Const 1, .i32And]
      (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m)) := by
    rintro _ rfl; unfold FuncPost
    have h3 : (3 : UInt32) &&& 31 = 3 := by decide
    have hsh : (e >>> (3 &&& 31)).toNat = e.toNat / 8 := by
      rw [h3, UInt32.toNat_shiftRight]
      have : (3 : UInt32).toNat % 32 = 3 := by decide
      rw [this, Nat.shiftRight_eq_div_pow]
    have hmax : exprMaxEntries = 20971519 := rfl
    have hms : Kernel.memSizeBytes = 2147483648 := rfl
    have h62 : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
    have hbd1 : (e >>> (3 &&& 31)).toNat + (0x62000000 : UInt32).toNat < 2 ^ 32 := by omega
    have hbd2 : (e >>> (3 &&& 31)).toNat + (0x62000000 : UInt32).toNat + 1 ≤ m.sizeBytes := by omega
    apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU
    simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
    apply wp_i32Load8U_add hbd1 hbd2
    apply wp_localGet; apply wp_i32Const; apply wp_i32And; apply wp_i32ShrU
    apply wp_i32Const; apply wp_i32And; apply wp_nil
    simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
    refine ⟨Or.inl trivial, ?_, trivial, trivial⟩
    have h31 : (e &&& 7) &&& 31 = e &&& 7 := by
      apply u32_eq_of_toNat
      have hle : (e &&& 7).toNat ≤ 7 := by rw [UInt32.toNat_and]; exact Nat.and_le_right
      rw [UInt32.toNat_and]
      have : (31 : UInt32).toNat = 2 ^ 5 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    rw [h3, UInt32.add_comm (e >>> 3) 0x62000000, h31, hbit0]
  rintro _ rfl; unfold FuncPost
  simp only [List.cons_append, List.nil_append]
  apply wp_localGet; apply wp_i32Eqz
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
  apply wp_ifElse_false (by rw [beq_false_of_ne heNe0]; rfl); apply wp_nil
  apply wp_localGet
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
  refine wp_call henv49 decode_expr_get_has_lp (by rfl) (htr49 _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩
  refine ⟨[0], by simp [hstk1, takeResults], ?_⟩
  rw [hg1, hm1]
  apply wp_i32Eqz
  apply wp_ifElse_true (by decide)
  apply wp_i32Const; apply wp_ret
  exact ⟨Or.inr rfl, rfl, rfl, rfl⟩

-- =============================================================================
-- 2. `$env_find` (Miss) & `$env_insert` (Complete) Bytecode Triples
-- =============================================================================

/-- Total-correctness `WasmTriple` for `$env_find` (func 227) returning `[0]` with
    zero memory/global writes whenever `env.find? name = none` and `1 < g 5 ∨ g 40 = 65535`. -/
theorem env_find_miss_triple {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {name : UInt32}
    (hnameLt : name.toNat < 2097151) (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hfresh : VEnv.find? env name = none) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [name], g, m, []⟩)
      envFindInstrs
      (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m)) := by
  have henvHash : envM FuncId.chk_name_hash =
      some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_name_hash } := by
    rw [hext FuncId.chk_name_hash (by decide) (by decide)]; rfl
  have henvAddr : envM FuncId.chk_decl_addr =
      some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := by
    rw [hext FuncId.chk_decl_addr (by decide) (by decide)]; rfl
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hmem := A.mem_size
  have hmaskLe := A.env_mask_bound
  rintro _ rfl; unfold envFindInstrs FuncPost
  apply wp_globalGet; apply wp_i32Const; apply wp_i32LeU
  by_cases hg5le : g 5 ≤ 1
  · -- Empty env (`g 5 ≤ 1`): sets `g 40 := 0xFFFF` (which already equals `g 40`!) and returns `0`
    have hg40 : g 40 = 65535 := by
      rcases hgInit with hgt | heq
      · rw [UInt32.le_iff_toNat_le] at hg5le; have : (1 : UInt32).toNat = 1 := rfl; omega
      · exact heq
    apply wp_ifElse_true (by simp [hg5le, boolToU32])
    apply wp_i32Const; apply wp_globalSet; apply wp_i32Const; apply wp_ret
    have hgEq : setAt g 40 65535 = g := funext (fun i => by
      by_cases hi : i = 40
      · subst hi; simp [setAt, hg40]
      · simp [setAt, beq_false_of_ne hi])
    exact ⟨Or.inr rfl, rfl, hgEq, rfl⟩
  · -- Non-empty env (`1 < g 5`): bounded linear probe loop (`probes ≤ g 40`), never matches `name`
    apply wp_ifElse_false (by simp [hg5le, boolToU32]); apply wp_nil
    apply wp_globalGet; apply wp_localSet
    apply wp_localGet
    simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals,
      List.getD, List.getElem?_cons_zero, Option.getD_some]
    refine wp_call henvHash decode_chk_name_hash (by rfl)
      (chk_name_hash_triple name hnameLt A.mem_size _ rfl) ?_
    rintro st1 ⟨hstk1, hg1, hm1⟩
    refine ⟨[chkNameHash m name], by simp [hstk1, takeResults], ?_⟩
    rw [hg1, hm1]
    apply wp_localGet; apply wp_i32And; apply wp_localSet
    apply wp_i32Const; apply wp_localSet
    apply wp_block
    let Inv : StatePred := fun s =>
      s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧
      s.locals 0 = name ∧ s.locals 1 = g 40 ∧
      (s.locals 2).toNat ≤ (g 40).toNat ∧ (s.locals 3).toNat ≤ (g 40).toNat + 1
    refine wp_loop Inv (fun s => (g 40).toNat + 1 - (s.locals 3).toNat) ?_ ?_
    · refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · simp [setAt, initLocals]
      · simp [setAt]
      · simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        rw [UInt32.toNat_and]; exact Nat.and_le_right
      · simp [setAt]
    · intro k s ⟨⟨hgs, hms', hstks, hl0, hl1, hl2, hl3⟩, hmeas⟩
      rcases s with ⟨loc, gs, ms, stks⟩
      dsimp only at hgs hms' hstks hl0 hl1 hl2 hl3 hmeas
      cases hgs; cases hms'; cases hstks
      unfold envFindLoopBody
      apply wp_localGet; apply wp_localGet; apply wp_i32GtU
      rw [hl1]
      by_cases hgt : g 40 < loc 3
      · -- `probes > g 40`: `brIf 1` exits the enclosing block and returns `[0]`
        apply wp_brIf
        · intro _; apply wp_i32Const; apply wp_nil; exact ⟨Or.inl rfl, rfl, rfl, rfl⟩
        · intro h; simp [hgt, boolToU32] at h
      · refine wp_brIf (fun h => by simp [hgt, boolToU32] at h) (fun _ => ?_)
        have hl3le : (loc 3).toNat ≤ (g 40).toNat := by
          rw [UInt32.lt_iff_toNat_lt] at hgt; omega
        have ha := envHtAddr_toNat (loc 2) (by omega)
        have hhtEq : (0x34800000 : UInt32) + (loc 2 <<< (2 &&& 31)) = envHtAddr (loc 2) := by
          have h2 : (2 : UInt32) &&& 31 = 2 := by decide
          rw [h2]; rfl
        apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
        rw [hhtEq]
        apply wp_i32Load0 (by omega); apply wp_localSet
        apply wp_localGet; apply wp_i32Eqz
        simp only [setAt, beq_self_eq_true, ↓reduceIte]
        let cur := m.read32 (envHtAddr (loc 2))
        by_cases hcur0 : cur = 0
        · apply wp_ifElse_true (by change (boolToU32 (cur == 0) != 0) = true; rw [hcur0]; rfl)
          apply wp_i32Const; apply wp_ret
          exact ⟨Or.inr trivial, rfl, rfl, rfl⟩
        · apply wp_ifElse_false (by change (boolToU32 (cur == 0) != 0) = false; rw [beq_false_of_ne hcur0]; rfl); apply wp_nil
          obtain ⟨hcurLt, d, hfind, _, _⟩ := A.env_ht_sound (loc 2) hl2 hcur0
          have hcurLtN : cur.toNat < 524287 := hcurLt
          have hda := declAddr_toNat cur hcurLt
          have hcurNe : m.read32 (declAddr cur + 4) ≠ name := fun hEq => by
            change env.find? (m.read32 (declAddr cur + 4)) = some d at hfind
            rw [hEq, hfresh] at hfind; cases hfind
          apply wp_localGet
          simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine wp_call henvAddr Proofs.DeclAlloc.decode_chk_decl_addr (by rfl)
            (chk_decl_addr_triple envM cur g m _ rfl) ?_
          rintro st2 ⟨hstk2, hg2, hm2⟩
          refine ⟨[declAddr cur], by simp [hstk2, takeResults], ?_⟩
          rw [hg2, hm2]
          apply wp_i32Const; apply wp_i32Add
          have hbd4 : (declAddr cur + 4).toNat + 4 ≤ m.sizeBytes := by
            rw [UInt32.toNat_add, hda]; have : (4 : UInt32).toNat = 4 := rfl; omega
          apply wp_i32Load0 hbd4; apply wp_localSet
          apply wp_localGet; apply wp_localGet; apply wp_i32Eq
          simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0]
          apply wp_ifElse_false (by change (boolToU32 (m.read32 (declAddr cur + 4) == name) != 0) = false; rw [beq_false_of_ne hcurNe]; rfl); apply wp_nil
          apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localGet; apply wp_i32And
          simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl1]
          apply wp_localSet
          apply wp_localGet; apply wp_i32Const; apply wp_i32Add
          simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          apply wp_localSet; apply wp_br
          have h3p1 : (loc 3 + 1).toNat = (loc 3).toNat + 1 := by
            rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
          refine ⟨⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
          · simp [setAt, hl0]
          · simp [setAt, hl1]
          · simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
            rw [UInt32.toNat_and]; exact Nat.and_le_right
          · simp only [setAt, beq_self_eq_true, ↓reduceIte, h3p1]; omega
          · simp only [setAt, beq_self_eq_true, ↓reduceIte, h3p1]; omega

/-- Total-correctness `WasmTriple` for `$env_insert` (func 228) returning `[1]`
    when `¬(g 5 ≤ 1)`, no-grow holds, `IsPow2Mask (g 40)`, `envHtOccupied m (g 40) < (g 40).toNat + 1`,
    and no existing occupied slot has name `name`. -/
theorem env_insert_complete_triple {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {m : ByteMem} {g : Nat → UInt32} {did name : UInt32}
    (hsize : Kernel.memSizeBytes ≤ m.sizeBytes)
    (hdidLt : did.toNat < declMaxEntries)
    (hdName : m.read32 (declAddr did + 4) = name)
    (hnameLt : name.toNat < 2097151)
    (hg5Gt1 : ¬(g 5 ≤ 1))
    (hnoGrow : ¬(g 40 < (0xFFFFF : UInt32) ∧ g 40 >>> (1 : UInt32) < g 5))
    (hmaskLe : (g 40).toNat ≤ 0xFFFFF)
    (hpow2 : IsPow2Mask (g 40))
    (hocc : envHtOccupied m (g 40) < (g 40).toNat + 1)
    (hNoDup : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let cur := m.read32 (envHtAddr slot)
      cur ≠ 0 → cur.toNat < declMaxEntries ∧ m.read32 (declAddr cur + 4) ≠ name) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [did], g, m, []⟩)
      envInsertInstrs
      (FuncPost (fun st' =>
        st'.stack = [1] ∧ st'.globals = g ∧
        st'.mem.sizeBytes = m.sizeBytes ∧
        envHtOccupied st'.mem (g 40) ≤ envHtOccupied m (g 40) + 1 ∧
        ∃ slot : UInt32, slot.toNat ≤ (g 40).toNat ∧
          m.store32 (envHtAddr slot) did = some st'.mem)) := by
  obtain ⟨emptySlot, hEmptyLe, hEmpty0⟩ := exists_empty_envHt_slot hmaskLe hocc
  have henvHash : envM FuncId.chk_name_hash =
      some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_name_hash } := by
    rw [hext FuncId.chk_name_hash (by decide) (by decide)]; rfl
  have henvAddr : envM FuncId.chk_decl_addr =
      some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := by
    rw [hext FuncId.chk_decl_addr (by decide) (by decide)]; rfl
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hdmax : declMaxEntries = 524287 := rfl
  have hda := declAddr_toNat did hdidLt
  have hngCond : (boolToU32 (decide (g 40 < 1048575)) &&&
      boolToU32 (decide (g 40 >>> (1 &&& 31) < g 5))) = 0 := by
    have h1 : (1 : UInt32) &&& 31 = 1 := by decide
    rw [h1]
    by_cases h1lt : g 40 < 1048575
    · have h2not : ¬(g 40 >>> (1 : UInt32) < g 5) := fun h2 => hnoGrow ⟨h1lt, h2⟩
      simp [h1lt, h2not, boolToU32]
    · simp [h1lt, boolToU32]
  rintro _ rfl; unfold envInsertInstrs FuncPost
  apply wp_globalGet; apply wp_i32Const; apply wp_i32LeU
  apply wp_ifElse_false (by simp [hg5Gt1, boolToU32]); apply wp_nil
  apply wp_globalGet; apply wp_i32Const; apply wp_i32LtU
  apply wp_globalGet; apply wp_globalGet; apply wp_i32Const; apply wp_i32ShrU; apply wp_i32GtU
  apply wp_i32And; rw [hngCond]
  apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_globalGet; apply wp_localSet
  apply wp_localGet
  simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals,
    List.getD, List.getElem?_cons_zero, Option.getD_some]
  refine wp_call henvAddr Proofs.DeclAlloc.decode_chk_decl_addr (by rfl)
    (chk_decl_addr_triple envM did g m _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩
  refine ⟨[declAddr did], by simp [hstk1, takeResults], ?_⟩
  rw [hg1, hm1]
  apply wp_i32Const; apply wp_i32Add
  have hbd4 : (declAddr did + 4).toNat + 4 ≤ m.sizeBytes := by
    rw [UInt32.toNat_add, hda]; have : (4 : UInt32).toNat = 4 := rfl; omega
  apply wp_i32Load0 hbd4; rw [hdName]; apply wp_localSet
  apply wp_localGet
  simp only [setAt, beq_self_eq_true, ↓reduceIte]
  refine wp_call henvHash decode_chk_name_hash (by rfl)
    (chk_name_hash_triple name hnameLt hsize _ rfl) ?_
  rintro st2 ⟨hstk2, hg2, hm2⟩
  refine ⟨[chkNameHash m name], by simp [hstk2, takeResults], ?_⟩
  rw [hg2, hm2]
  apply wp_localGet; apply wp_i32And; apply wp_localSet
  apply wp_i32Const; apply wp_localSet
  apply wp_block
  let startSlot := chkNameHash m name &&& g 40
  have hstartLe : startSlot.toNat ≤ (g 40).toNat := by
    rw [UInt32.toNat_and]; exact Nat.and_le_right
  have hdistLe : distMod (g 40) startSlot emptySlot ≤ (g 40).toNat := by
    unfold distMod; split <;> omega
  let Inv : StatePred := fun s =>
    s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧
    s.locals 0 = did ∧ s.locals 1 = name ∧ s.locals 2 = g 40 ∧
    (s.locals 3).toNat ≤ (g 40).toNat ∧
    (s.locals 4).toNat + distMod (g 40) (s.locals 3) emptySlot ≤ (g 40).toNat
  refine wp_loop Inv (fun s => distMod (g 40) (s.locals 3) emptySlot) ?_ ?_
  · refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [setAt, initLocals]
    · simp [setAt]
    · simp [setAt]
    · simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hstartLe
    · simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      have : (0 : UInt32).toNat = 0 := rfl; rw [this, Nat.zero_add]; exact hdistLe
  · intro k s ⟨⟨hgs, hms', hstks, hl0, hl1, hl2, hl3, hl4⟩, hmeas⟩
    rcases s with ⟨loc, gs, ms, stks⟩
    dsimp only at hgs hms' hstks hl0 hl1 hl2 hl3 hl4 hmeas
    cases hgs; cases hms'; cases hstks
    have hnotGt : ¬(g 40 < loc 4) := by rw [UInt32.lt_iff_toNat_lt]; omega
    unfold envInsertLoop
    apply wp_localGet; apply wp_localGet; apply wp_i32GtU
    rw [hl2]
    refine wp_brIf (fun h => by simp [hnotGt, boolToU32] at h) (fun _ => ?_)
    have ha := envHtAddr_toNat (loc 3) (by omega)
    have hhtEq : (880803840 : UInt32) + (loc 3 <<< (2 &&& 31)) = envHtAddr (loc 3) := by
      have h2 : (2 : UInt32) &&& 31 = 2 := by decide
      rw [h2]; rfl
    apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
    rw [hhtEq]; apply wp_localSet
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
    apply wp_i32Load0 (by omega); apply wp_localSet
    apply wp_localGet; apply wp_i32Eqz; simp only [setAt, beq_self_eq_true, ↓reduceIte]
    let cur := m.read32 (envHtAddr (loc 3))
    by_cases hcur0 : cur = 0
    · -- Found empty slot! Store `did` and return `[1]`!
      apply wp_ifElse_true (by change (boolToU32 (cur == 0) != 0) = true; rw [hcur0]; rfl)
      apply wp_localGet; apply wp_localGet
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0]
      apply wp_i32Store0 (by omega); intro m1 hm1
      apply wp_i32Const; apply wp_ret
      have hocc' : envHtOccupied m1 (g 40) ≤ envHtOccupied m (g 40) + 1 := by
        unfold envHtOccupied
        refine countP_le_succ_of_single_diff _ _ (loc 3).toNat _ List.nodup_range (fun i hi hne => ?_)
        rw [List.mem_range] at hi
        have hiu : (UInt32.ofNat i).toNat = i := by
          change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        have hia := envHtAddr_toNat (UInt32.ofNat i) (by omega)
        have hhtW : (envHtAddr (loc 3)).toNat + 4 ≤ 2 ^ 32 := by rw [ha]; omega
        have hr : ∀ j : UInt32, j.toNat < 4 →
            m1.read8 (envHtAddr (UInt32.ofNat i) + j) = m.read8 (envHtAddr (UInt32.ofNat i) + j) := by
          intro j hj
          have hx : (envHtAddr (UInt32.ofNat i) + j).toNat = 0x34800000 + i * 4 + j.toNat := by
            rw [UInt32.toNat_add, hia, hiu]; omega
          exact ByteMem.read8_store32_disjoint hm1 hhtW (by rw [ha, hx]; omega)
        have h32 : m1.read32 (envHtAddr (UInt32.ofNat i)) = m.read32 (envHtAddr (UInt32.ofNat i)) := by
          unfold ByteMem.read32
          have h0 := hr 0 (by decide); simp only [UInt32.add_zero] at h0
          rw [h0, hr 1 (by decide), hr 2 (by decide), hr 3 (by decide)]
        rw [h32]
      exact ⟨Or.inr trivial, rfl, rfl, ByteMem.store32_sizeBytes hm1, hocc', loc 3, hl3, hm1⟩
    · -- Occupied slot: verify name ≠ `name`, advance `slot` and `probes`, `br 0`
      apply wp_ifElse_false (by change (boolToU32 (cur == 0) != 0) = false; rw [beq_false_of_ne hcur0]; rfl); apply wp_nil
      obtain ⟨hcurLt, hcurNe⟩ := hNoDup (loc 3) hl3 hcur0
      have hcurLtN : cur.toNat < 524287 := hcurLt
      have hca := declAddr_toNat cur hcurLt
      apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
      refine wp_call henvAddr Proofs.DeclAlloc.decode_chk_decl_addr (by rfl)
        (chk_decl_addr_triple envM cur g m _ rfl) ?_
      rintro st3 ⟨hstk3, hg3, hm3⟩
      refine ⟨[declAddr cur], by simp [hstk3, takeResults], ?_⟩
      rw [hg3, hm3]
      apply wp_i32Const; apply wp_i32Add
      have hbdC4 : (declAddr cur + 4).toNat + 4 ≤ m.sizeBytes := by
        rw [UInt32.toNat_add, hca]; have : (4 : UInt32).toNat = 4 := rfl; omega
      apply wp_i32Load0 hbdC4; apply wp_localSet
      apply wp_localGet; apply wp_localGet; apply wp_i32Eq
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl1]
      apply wp_ifElse_false (by change (boolToU32 (m.read32 (declAddr cur + 4) == name) != 0) = false; rw [beq_false_of_ne hcurNe]; rfl); apply wp_nil
      apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localGet; apply wp_i32And
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl2]
      apply wp_localSet
      apply wp_localGet; apply wp_i32Const; apply wp_i32Add
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      apply wp_localSet; apply wp_br
      have hneEmpty : loc 3 ≠ emptySlot := fun h => hcur0 (by rw [show cur = m.read32 (envHtAddr (loc 3)) from rfl, h, hEmpty0])
      have hdist := distMod_step_lt hpow2 (by omega) hl3 hEmptyLe hneEmpty
      have h4p1 : (loc 4 + 1).toNat = (loc 4).toNat + 1 := by
        rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
      refine ⟨⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [setAt, hl0]
      · simp [setAt, hl1]
      · simp [setAt, hl2]
      · simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hdist.1
      · simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h4p1]; omega
      · simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        rw [← hmeas]; exact hdist.2

end Proofs.Completeness
