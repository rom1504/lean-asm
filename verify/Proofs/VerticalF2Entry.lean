import Proofs.VerticalF2

/-!
  `Proofs.VerticalF2Entry` — Wave 19 Track 2:
  1. Dependent `BVar 0` substitution via `$r2_subst_bvar_leaf` (130) & `$r2_inst_rev_closed` (132)
     on `verticalEnv` (ZERO unproven callees!)
  2. `ArenaValid` preservation across fresh declaration writes & real Wasm32 `$env_insert` (233)
     on `verticalEnv` (ZERO unproven callees!) — handles arbitrary linear-probing chains!
  3. Binder & checking helpers: `$chk_count_lam_forall` (247), `$chk_inst_if_loose` (245),
     `$chk_app_check_dom` (242), `$r2_lctx_save` (118), `$r2_lctx_restore` (120),
     `$chk_lctx_cleanup` (248) on `verticalEnv` (ZERO unproven callees!)
  4. Real Wasm32 `$ensure_sort` (235) & `$chk_infer_sort` (244) over `ExtendsVerticalEnv`.
-/

namespace Proofs.VerticalF2Entry

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2

theorem step_i32Sub {env f is locals globals mem a b rest c st'}
    (h : byteEvalInstrs env f (.i32Sub :: is) ⟨locals, globals, mem, b :: a :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, (a - b) :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem eval_chk_decl_addr_any {envM : ModuleEnv} {fuel : Nat} {d : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs envM fuel
          [.i32Const 0x32800000, .localGet 0, .i32Const 6, .i32Shl, .i32Add]
          { locals := initLocals [d], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [declAddr d] ∧ st'.globals = g ∧ st'.mem = m := by
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_localGet h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_i32Shl h
  obtain ⟨_, _, h⟩ := step_i32Add h
  obtain ⟨rfl, rfl⟩ := step_nil h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem eval_chk_name_hash_any {envM : ModuleEnv} {fuel : Nat} {name : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs envM fuel
          [.i32Const 0x0200000C, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0,
           .localSet 1, .localGet 1, .localGet 0, .i32Xor, .i32Const 0x9E3779B1, .i32Mul]
          { locals := initLocals [name], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [chkNameHash m name] ∧ st'.globals = g ∧ st'.mem = m := by
  have hl0 : initLocals [name] 0 = name := rfl
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_i32Shl h
  obtain ⟨_, _, h⟩ := step_i32Add h
  obtain ⟨_, ea, _, hea, h⟩ := step_i32Load h
  have heaEq : ea = (0x0200000C : UInt32) + (name <<< (4 &&& 31)) := by
    rw [effectiveAddr_zero] at hea; exact Option.some.inj hea.symm
  rw [heaEq] at h
  obtain ⟨_, _, h⟩ := step_localSet h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at h; rw [hl0] at h
  obtain ⟨_, _, h⟩ := step_i32Xor h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_i32Mul h
  obtain ⟨rfl, rfl⟩ := step_nil h
  exact ⟨rfl, rfl, rfl, rfl⟩

-- =============================================================================
-- 1. Dependent `BVar 0` Substitution (`$r2_subst_bvar_leaf`, 130 & `$r2_inst_rev_closed`, 132)
-- =============================================================================

def r2SubstBvarLeafInstrs : List Instr :=
  [.localGet 1, .localGet 4, .i32LtU, .ifElse .empty [.localGet 0, .ret] [],
   .localGet 1, .localGet 4, .i32Sub, .localSet 5,
   .localGet 5, .localGet 3, .i32LtU,
   .ifElse .empty
     [.localGet 2, .localGet 3, .i32Const 1, .i32Sub, .localGet 5, .i32Sub,
      .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .ret]
     [],
   .localGet 1, .localGet 3, .i32Sub, .call 64]

theorem decode_r2_subst_bvar_leaf :
    Decode.decodeBody rawBody_r2_subst_bvar_leaf = some ⟨1, r2SubstBvarLeafInstrs⟩ := rfl

/--
  `$r2_subst_bvar_leaf(e, 0, sp, 1, 0)` returns `[m.read32 sp]` with ZERO writes and ZERO calls!
-/
theorem eval_r2_subst_bvar_leaf_zero {envM : ModuleEnv} {f : Nat}
    {e sp : UInt32} {g : Nat → UInt32} {m : ByteMem} {c : Control} {st' : ByteState}
    (h : byteEvalInstrs envM f r2SubstBvarLeafInstrs
          { locals := initLocals [e, 0, sp, 1, 0], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .ret ∧ st'.stack = [m.read32 sp] ∧ st'.globals = g ∧ st'.mem = m := by
  unfold r2SubstBvarLeafInstrs at h
  have hl1 : initLocals [e, 0, sp, 1, 0] 1 = 0 := rfl
  have hl2 : initLocals [e, 0, sp, 1, 0] 2 = sp := rfl
  have hl3 : initLocals [e, 0, sp, 1, 0] 3 = 1 := rfl
  have hl4 : initLocals [e, 0, sp, 1, 0] 4 = 0 := rfl
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl1] at h
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl4] at h
  obtain ⟨_, _, h⟩ := step_i32LtU h
  obtain ⟨_, _, h⟩ := step_ifElse_false_empty (by decide) h
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl1] at h
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl4] at h
  obtain ⟨_, _, h⟩ := step_i32Sub h
  obtain ⟨_, _, h⟩ := step_localSet h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_iff_eq, show (3 : Nat) ≠ 5 by decide, ↓reduceIte] at h; rw [hl3] at h
  obtain ⟨_, _, h⟩ := step_i32LtU h
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) h
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (2 : Nat) ≠ 5 by decide, ↓reduceIte] at hth; rw [hl2] at hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (3 : Nat) ≠ 5 by decide, ↓reduceIte] at hth; rw [hl3] at hth
  obtain ⟨_, _, hth⟩ := step_i32Const hth
  obtain ⟨_, _, hth⟩ := step_i32Sub hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
  obtain ⟨_, _, hth⟩ := step_i32Sub hth
  obtain ⟨_, _, hth⟩ := step_i32Const hth
  obtain ⟨_, _, hth⟩ := step_i32Shl hth
  obtain ⟨_, _, hth⟩ := step_i32Add hth
  have hzero : sp + (((((1 : UInt32) - 1) - ((0 : UInt32) - 0)) <<< (2 &&& 31))) = sp := by
    have h0 : (((((1 : UInt32) - 1) - ((0 : UInt32) - 0)) <<< (2 &&& 31))) = 0 := by decide
    rw [h0, UInt32.add_zero]
  rw [hzero] at hth
  obtain ⟨_, ea, _, hea, hth⟩ := step_i32Load hth
  have heaEq : ea = sp := by rw [effectiveAddr_zero] at hea; exact Option.some.inj hea.symm
  rw [heaEq] at hth
  obtain ⟨rfl, rfl⟩ := step_ret hth
  rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
  · cases h1
  · cases h1
  · cases h1
  · exact ⟨rfl, rfl, rfl, rfl⟩

/--
  `$r2_inst_rev_closed(BVar 0, sp, 1, 0)` on any `envM` with `envM 130 = verticalEnv 130`:
  Returns `[m.read32 sp]` with ZERO writes, matching `(.bvar 0).instantiate1 (denoteExpr (m.read32 sp))`!
-/
theorem r2_inst_rev_closed_bvar0_sound
    {envM : ModuleEnv} (h130 : envM 130 = verticalEnv 130)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {e sp res : UInt32}
    (heV : A.exprValid e) (heBvar : A.denoteExpr e = .bvar 0)
    (hExec : byteExecRaw envM f rawBody_r2_inst_rev_closed [e, sp, 1, 0] g m = some ([res], g', m')) :
    res = m.read32 sp ∧ g' = g ∧ m' = m ∧
    A.denoteExpr res = (A.denoteExpr e).instantiate1 (A.denoteExpr (m.read32 sp)) := by
  obtain ⟨rest, hdec⟩ := decode_r2_inst_rev_closed_prefix
  obtain ⟨c, st', hc, hev, hstk, hg', hm'⟩ := byteExecRaw_inv hdec hExec
  unfold r2InstRevClosedPrefix at hev
  simp only [List.cons_append, List.nil_append] at hev
  have hl0 : initLocals [e, sp, 1, 0] 0 = e := rfl
  have hl1 : initLocals [e, sp, 1, 0] 1 = sp := rfl
  have hl2 : initLocals [e, sp, 1, 0] 2 = 1 := rfl
  have hl3 : initLocals [e, sp, 1, 0] 3 = 0 := rfl
  have hbase : (109051904 : UInt32) + (e <<< (5 &&& 31)) = exprAddr e := rfl
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Shl hev
  obtain ⟨_, _, hev⟩ := step_i32Add hev; rw [hbase] at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, ea1, _, hea1, hev⟩ := step_i32Load hev
  have hea1Eq : ea1 = exprAddr e + 24 := by
    rw [effectiveAddr_exprOffset (A.expr_valid_lt e heV) (by decide)] at hea1
    exact Option.some.inj hea1.symm
  have hlbr1 : m.read32 (exprAddr e + 24) = 1 := by
    have h := A.expr_lbr_sound e heV
    rw [heBvar] at h; simp only [VExpr.looseBVarRange] at h
    have h1 : (1 : UInt32).toBitVec.toNat = 1 := rfl
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by rw [h1]; exact h))
  rw [hea1Eq, hlbr1] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_iff_eq, show (3 : Nat) ≠ 4 by decide, ↓reduceIte] at hev; rw [hl3] at hev
  obtain ⟨_, _, hev⟩ := step_i32LeU hev
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, ea2, _, hea2, hev⟩ := step_i32Load hev
  have hea2Eq : ea2 = exprAddr e := by rw [effectiveAddr_zero] at hea2; exact Option.some.inj hea2.symm
  have hspec := A.expr_node_spec e heV; rw [heBvar] at hspec; rcases hspec with ⟨htag0, ha0⟩
  rw [hea2Eq, htag0] at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 5 by decide, show (0 : Nat) ≠ 4 by decide, ↓reduceIte] at hth
  rw [hl0] at hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (4 : Nat) ≠ 5 by decide, beq_self_eq_true, ↓reduceIte] at hth
  obtain ⟨_, ea3, _, hea3, hth⟩ := step_i32Load hth
  have hea3Eq : ea3 = exprAddr e + 4 := by
    rw [effectiveAddr_exprOffset (A.expr_valid_lt e heV) (by decide)] at hea3
    exact Option.some.inj hea3.symm
  have haEq0 : m.read32 (exprAddr e + 4) = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ha0)
  rw [hea3Eq, haEq0] at hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 5 by decide, show (1 : Nat) ≠ 4 by decide, ↓reduceIte] at hth
  rw [hl1] at hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (2 : Nat) ≠ 5 by decide, show (2 : Nat) ≠ 4 by decide, ↓reduceIte] at hth
  rw [hl2] at hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (3 : Nat) ≠ 5 by decide, show (3 : Nat) ≠ 4 by decide, ↓reduceIte] at hth
  rw [hl3] at hth
  have henv130 : envM 130 = some { numParams := 5, numResults := 1, rawBytes := rawBody_r2_subst_bvar_leaf } := by
    rw [h130]; rfl
  obtain ⟨_, _, argsL, _, resStL, retValsL, _, _, _, hpopL, _, hcallL, htakeL, hth⟩ :=
    step_call henv130 decode_r2_subst_bvar_leaf hth
  simp only [popArgs] at hpopL
  obtain ⟨hargsL, hcsL⟩ := Prod.mk.inj (Option.some.inj hpopL)
  rw [← hargsL] at hcallL; rw [← hcsL] at hth
  simp only [List.nil_append, List.cons_append] at hcallL
  obtain ⟨_, hstkL, hgL, hmL⟩ := eval_r2_subst_bvar_leaf_zero hcallL
  rw [hstkL] at htakeL; simp only [takeResults] at htakeL; cases htakeL
  obtain ⟨rfl, rfl⟩ := step_ret hth
  rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
  · cases h1
  · cases h1
  · cases h1
  · simp only [List.append_nil] at hstk
    have hres : res = m.read32 sp := (List.cons.inj hstk).1.symm
    rw [hres]
    refine ⟨rfl, hg'.symm.trans hgL, hm'.symm.trans hmL, ?_⟩
    rw [heBvar]
    simp only [VExpr.instantiate1, VExpr.instantiate1At, Nat.not_lt_zero, ↓reduceIte]
    exact (VExpr.liftBVars_zero 0 (A.denoteExpr (m.read32 sp))).symm

-- =============================================================================
-- 2. `ArenaValid` Preservation across `$env_insert` (func 233) — ZERO Unproven Callees!
-- =============================================================================

/--
  Helper: stepping the `$env_insert` linear-probing loop (`envInsertLoop`) starting from
  `(slot = probeSlot startSlot mask k, probes = k)`.
  If it returns `[1]` (via `.ret`), there exists `j ≥ k` with `j ≤ mask.toNat` such that:
  - every slot `probeSlot startSlot mask t` for `k ≤ t < j` was non-empty (`≠ 0`),
  - `slot* = probeSlot startSlot mask j` was empty (`= 0`),
  - `m'` is obtained from `m` by `m.store32 (envHtAddr slot*) did = some m'`,
  - `g' = g`!
-/
theorem eval_env_insert_loop
    {envM : ModuleEnv} (h4 : envM 4 = verticalEnv 4) (h222 : envM 213 = verticalEnv 213)
    {f : Nat} {did dname mask startSlot : UInt32} {g : Nat → UInt32} {m : ByteMem}
    (_hstartLe : startSlot.toNat ≤ mask.toNat) (hmaskLe : mask.toNat ≤ 0x1FFFFF)
    {k : Nat} {locals : Nat → UInt32} {c : Control} {st' : ByteState} {res : UInt32}
    (hl0 : locals 0 = did) (hl1 : locals 1 = dname) (hl2 : locals 2 = mask)
    (hl3 : locals 3 = probeSlot startSlot mask k) (hl4 : locals 4 = UInt32.ofNat k)
    (hkLe : k ≤ mask.toNat + 1)
    (hloop : byteEvalInstr envM f (.loop .empty envInsertLoop) ⟨locals, g, m, []⟩ = .ok c st')
    (hret : c = .ret ∧ takeResults 1 st'.stack = some [res] ∧ res ≠ 0) :
    ∃ j : Nat, k ≤ j ∧ j ≤ mask.toNat ∧
      (∀ t : Nat, k ≤ t → t < j → m.read32 (envHtAddr (probeSlot startSlot mask t)) ≠ 0) ∧
      m.read32 (envHtAddr (probeSlot startSlot mask j)) = 0 ∧
      m.store32 (envHtAddr (probeSlot startSlot mask j)) did = some st'.mem ∧
      st'.globals = g := by
  induction f using Nat.strongRecOn generalizing k locals with
  | ind f ih =>
    obtain ⟨fb, cb, st1, hlt, hbody, hcont⟩ := step_loop_instr hloop
    unfold envInsertLoop at hbody
    obtain ⟨_, _, hbody⟩ := step_localGet hbody; rw [hl4] at hbody
    obtain ⟨_, _, hbody⟩ := step_localGet hbody; rw [hl2] at hbody
    obtain ⟨_, _, hbody⟩ := step_i32GtU hbody
    rcases step_brIf hbody with ⟨_, rfl, rfl⟩ | ⟨hnotGt, _, _, hbody⟩
    · -- `brIf 1` taken -> `cb = .br 1`, so `c = .br 0`, contradicting `c = .ret`!
      rcases hcont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, rfl, _⟩ | ⟨h1, _⟩
      · cases h1
      · cases h1
      · cases hret.1
      · cases h1
    · -- `k ≤ mask.toNat`
      have hkLeM : k ≤ mask.toNat := Decidable.byContradiction fun hgt => by
        have hgt' : mask.toNat < k := by omega
        have hof : (UInt32.ofNat k).toNat = k := by
          rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        have hltU : mask < UInt32.ofNat k := by rw [UInt32.lt_iff_toNat_lt, hof]; exact hgt'
        simp [hltU, boolToU32] at hnotGt
      obtain ⟨_, _, hbody⟩ := step_i32Const hbody
      obtain ⟨_, _, hbody⟩ := step_localGet hbody; rw [hl3] at hbody
      obtain ⟨_, _, hbody⟩ := step_i32Const hbody
      obtain ⟨_, _, hbody⟩ := step_i32Shl hbody
      obtain ⟨_, _, hbody⟩ := step_i32Add hbody
      have hslotAddr : (880803840 : UInt32) + (probeSlot startSlot mask k <<< (2 &&& 31)) =
          envHtAddr (probeSlot startSlot mask k) := rfl
      rw [hslotAddr] at hbody
      obtain ⟨_, _, hbody⟩ := step_localSet hbody
      obtain ⟨_, _, hbody⟩ := step_localGet hbody
      simp only [setAt, beq_self_eq_true, ↓reduceIte] at hbody
      obtain ⟨_, ea, _, hea, hbody⟩ := step_i32Load hbody
      have heaEq : ea = envHtAddr (probeSlot startSlot mask k) := by
        rw [effectiveAddr_zero] at hea; exact Option.some.inj hea.symm
      rw [heaEq] at hbody
      obtain ⟨_, _, hbody⟩ := step_localSet hbody
      obtain ⟨_, _, hbody⟩ := step_localGet hbody
      simp only [setAt, beq_self_eq_true, ↓reduceIte] at hbody
      obtain ⟨_, _, hbody⟩ := step_i32Eqz hbody
      by_cases hcur0 : m.read32 (envHtAddr (probeSlot startSlot mask k)) = 0
      · -- Found empty slot at `j = k`!
        rw [hcur0] at hbody
        obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hbody
        obtain ⟨_, _, hth⟩ := step_localGet hth
        simp only [setAt, beq_iff_eq, show (7 : Nat) ≠ 5 by decide, beq_self_eq_true, ↓reduceIte] at hth
        obtain ⟨_, _, hth⟩ := step_localGet hth
        simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 5 by decide, show (0 : Nat) ≠ 7 by decide, ↓reduceIte] at hth
        rw [hl0] at hth
        obtain ⟨_, eaS, mS, _, heaS, hstS, hth⟩ := step_i32Store hth
        have heaSEq : eaS = envHtAddr (probeSlot startSlot mask k) := by
          rw [effectiveAddr_zero] at heaS; exact Option.some.inj heaS.symm
        rw [heaSEq] at hstS
        obtain ⟨_, _, hth⟩ := step_i32Const hth
        obtain ⟨rfl, rfl⟩ := step_ret hth
        rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · rcases hcont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · exact ⟨k, Nat.le_refl _, hkLeM, fun t h1 h2 => by omega, hcur0, hstS, rfl⟩
      · -- Slot `k` is occupied (`cur ≠ 0`), check duplicate name then advance to `k + 1`
        have hcondF : (boolToU32 (m.read32 (envHtAddr (probeSlot startSlot mask k)) == 0) != 0) = false := by
          have hb : (m.read32 (envHtAddr (probeSlot startSlot mask k)) == 0) = false := beq_false_of_ne hcur0
          rw [hb]; decide
        obtain ⟨_, _, hbody⟩ := step_ifElse_false_empty hcondF hbody
        obtain ⟨_, _, hbody⟩ := step_localGet hbody
        simp only [setAt, beq_self_eq_true, ↓reduceIte] at hbody
        have henv222 : envM 213 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := by
          rw [h222]; rfl
        obtain ⟨_, _, _, _, _, _, _, _, _, hp222, _, hc222, ht222, hbody⟩ :=
          step_call henv222 decode_chk_decl_addr hbody
        simp only [popArgs] at hp222; cases hp222
        simp only [List.nil_append] at hc222
        obtain ⟨_, hs222, hg222, hm222⟩ := eval_chk_decl_addr_any hc222
        rw [hs222] at ht222; simp only [takeResults] at ht222; cases ht222
        rw [hg222, hm222] at hbody; dsimp only at hbody
        obtain ⟨_, _, hbody⟩ := step_i32Const hbody
        obtain ⟨_, _, hbody⟩ := step_i32Add hbody
        obtain ⟨_, eaN, _, heaN, hbody⟩ := step_i32Load hbody
        obtain ⟨_, _, hbody⟩ := step_localSet hbody
        obtain ⟨_, _, hbody⟩ := step_localGet hbody
        simp only [setAt, beq_self_eq_true, ↓reduceIte] at hbody
        obtain ⟨_, _, hbody⟩ := step_localGet hbody
        simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 6 by decide, show (1 : Nat) ≠ 5 by decide,
          show (1 : Nat) ≠ 7 by decide, ↓reduceIte] at hbody
        rw [hl1] at hbody
        obtain ⟨_, _, hbody⟩ := step_i32Eq hbody
        by_cases hdup : m.read32 eaN = dname
        · -- Duplicate branch returns `[0]`, contradicting `st'.stack = [1]`!
          rw [hdup] at hbody
          obtain ⟨_, _, _, _, _, _, hthD, hrestD⟩ := step_ifElse_true (by simp [boolToU32]) hbody
          -- Trace `set_error; i32.const 0; ret`:
          obtain ⟨_, _, hthD⟩ := step_i32Const hthD
          obtain ⟨_, _, hthD⟩ := step_localGet hthD
          obtain ⟨_, _, hthD⟩ := step_localGet hthD
          have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
            rw [h4]; rfl
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hthD⟩ := step_call henv4 decode_set_error hthD
          obtain ⟨_, _, hthD⟩ := step_i32Const hthD
          obtain ⟨rfl, rfl⟩ := step_ret hthD
          rcases hrestD with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · rcases hcont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, rfl⟩
            · cases h1
            · cases h1
            · cases h1
            · have h0r : (0 : UInt32) = res := by simpa [takeResults] using hret.2.1
              exact absurd h0r.symm hret.2.2
        · -- Not duplicate -> advance `slot` and `probes`, `br 0`
          have hdupF : (boolToU32 (m.read32 eaN == dname) != 0) = false := by
            have hb : (m.read32 eaN == dname) = false := beq_false_of_ne hdup
            rw [hb]; decide
          obtain ⟨_, _, hbody⟩ := step_ifElse_false_empty hdupF hbody
          obtain ⟨_, _, hbody⟩ := step_localGet hbody
          simp only [setAt, beq_iff_eq, show (3 : Nat) ≠ 6 by decide, show (3 : Nat) ≠ 5 by decide,
            show (3 : Nat) ≠ 7 by decide, ↓reduceIte] at hbody; rw [hl3] at hbody
          obtain ⟨_, _, hbody⟩ := step_i32Const hbody
          obtain ⟨_, _, hbody⟩ := step_i32Add hbody
          obtain ⟨_, _, hbody⟩ := step_localGet hbody
          simp only [setAt, beq_iff_eq, show (2 : Nat) ≠ 6 by decide, show (2 : Nat) ≠ 5 by decide,
            show (2 : Nat) ≠ 7 by decide, ↓reduceIte] at hbody; rw [hl2] at hbody
          obtain ⟨_, _, hbody⟩ := step_i32And hbody
          obtain ⟨_, _, hbody⟩ := step_localSet hbody
          obtain ⟨_, _, hbody⟩ := step_localGet hbody
          simp only [setAt, beq_iff_eq, show (4 : Nat) ≠ 3 by decide, show (4 : Nat) ≠ 6 by decide,
            show (4 : Nat) ≠ 5 by decide, show (4 : Nat) ≠ 7 by decide, ↓reduceIte] at hbody; rw [hl4] at hbody
          obtain ⟨_, _, hbody⟩ := step_i32Const hbody
          obtain ⟨_, _, hbody⟩ := step_i32Add hbody
          obtain ⟨_, _, hbody⟩ := step_localSet hbody
          obtain ⟨rfl, rfl⟩ := step_br hbody
          rcases hcont with ⟨h1, _⟩ | ⟨_, hnext⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
          · cases h1
          · have hnext4 : UInt32.ofNat k + 1 = UInt32.ofNat (k + 1) := by
              rw [show (1 : UInt32) = UInt32.ofNat 1 from rfl, ← UInt32.ofNat_add]
            have hl3' : setAt (setAt (setAt (setAt (setAt locals 7 (envHtAddr (probeSlot startSlot mask k))) 5
                (m.read32 (envHtAddr (probeSlot startSlot mask k)))) 6 (m.read32 eaN)) 3
                ((probeSlot startSlot mask k + 1) &&& mask)) 4 (UInt32.ofNat k + 1) 3 =
                probeSlot startSlot mask (k + 1) := by
              simp only [setAt, beq_iff_eq, show (3 : Nat) ≠ 4 by decide, beq_self_eq_true, ↓reduceIte]; rfl
            have hl4' : setAt (setAt (setAt (setAt (setAt locals 7 (envHtAddr (probeSlot startSlot mask k))) 5
                (m.read32 (envHtAddr (probeSlot startSlot mask k)))) 6 (m.read32 eaN)) 3
                ((probeSlot startSlot mask k + 1) &&& mask)) 4 (UInt32.ofNat k + 1) 4 =
                UInt32.ofNat (k + 1) := by
              simp only [setAt, beq_self_eq_true, ↓reduceIte, hnext4]
            obtain ⟨j, hkj, hjM, hprev, hj0, hst, hge⟩ := @ih fb hlt (k + 1) _
              (by simp [setAt, hl0]) (by simp [setAt, hl1]) (by simp [setAt, hl2])
              hl3' hl4' (by omega) hnext
            refine ⟨j, by omega, hjM, fun t ht1 ht2 => ?_, hj0, hst, hge⟩
            by_cases htk : t = k
            · subst htk; exact hcur0
            · exact hprev t (by omega) ht2
          · cases h1
          · cases h1

/--
  **Flagship Preservation Theorem (`env_insert_preserves_arena`)** on `verticalEnv` (ZERO unproven callees!):
  After a fresh declaration `d` is written at `declAddr did` (`did ≠ 0`, `did.toNat < declMaxEntries`,
  not referenced by any existing env HT slot), executing real Wasm32 **`$env_insert` (func 233)**
  returning `[1]` produces a post-state `(g', m')` satisfying **`ArenaValid m' g' (d :: env) []`**
  with the exact same `lvlValid`, `denoteLevel`, `exprValid`, `denoteExpr`!
-/
theorem eval_env_insert_preserves_arena
    {envM : ModuleEnv} (h4 : envM 4 = verticalEnv 4) (h222 : envM 213 = verticalEnv 213) (h223 : envM 214 = verticalEnv 214)
    {f : Nat} {m m1 : ByteMem} {g g1 : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {did : UInt32} {d : VDecl}
    (hdidNe0 : did ≠ 0) (hdidLt : did.toNat < declMaxEntries)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ did)
    (hfreshName : VEnv.find? env d.name = none)
    (hnameLt : d.name.toNat < 2097151)
    -- `m1` agrees with `m` everywhere outside `[declAddr did, declAddr did + 64)`
    (hm1Size : m1.sizeBytes = m.sizeBytes)
    (hm1Agree : ∀ a : UInt32, a.toNat < (declAddr did).toNat ∨ (declAddr did).toNat + 64 ≤ a.toNat →
      m1.read8 a = m.read8 a)
    -- `m1` encodes `d` at `declAddr did`
    (hdName : m1.read32 (declAddr did + 4) = d.name)
    (hdLpLen : (m1.read32 (declAddr did + 12)).toNat = d.lparams.length)
    (hdLpList : d.lparams.length = 0 ∨
      (0x2C ≤ (m1.read32 (declAddr did + 8)).toNat ∧
       (m1.read32 (declAddr did + 8)).toNat + d.lparams.length * 4 ≤ 0x32800000 ∧
       readU32ListFrom m1 (m1.read32 (declAddr did + 8)) 0 d.lparams.length = d.lparams))
    -- Auxiliary level-param/const-level lists live below Decl Arena (`< 0x32800000`)
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdTyV : A.exprValid (m1.read32 (declAddr did + 16)))
    (hdTyD : A.denoteExpr (m1.read32 (declAddr did + 16)) = d.type)
    -- `g1` has `g1 5 = did + 1` (with `1 < g1 5` and no HT grow triggered), all other globals = `g`
    (hg1Eq : g1 = setAt g 5 (did + 1))
    (hg1CntGt1 : ¬(g1 5 ≤ 1))
    (hg1CntBound : (g1 5).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g1 40 < 0xFFFFF ∧ g1 5 > g1 40 >>> 1))
    -- Real Wasm32 `$env_insert(did)` returns `[res]` with `res ≠ 0`
    {c : Control} {st' : ByteState} {res : UInt32}
    (hc : c = .normal ∨ c = .ret)
    (hresNe0 : res ≠ 0)
    (hev : byteEvalInstrs envM f envInsertInstrs { locals := initLocals [did], globals := g1, mem := m1, stack := [] } = .ok c st')
    (hstk : takeResults 1 st'.stack = some [res]) :
    st'.globals = g1 ∧
    memAgreeOn m st'.mem 0x2C 0x32800000 ∧
    ∃ A2 : ArenaValid st'.mem st'.globals (d :: env) [],
      A2.lvlValid = A.lvlValid ∧ A2.denoteLevel = A.denoteLevel ∧
      A2.exprValid = A.exprValid ∧ A2.denoteExpr = A.denoteExpr := by
  have hg2' : st'.globals = st'.globals := rfl
  have hm2' : st'.mem = st'.mem := rfl
  unfold envInsertInstrs at hev
  have hl0 : initLocals [did] 0 = did := rfl
  -- Step 1: `g1 5 <= 1` is false
  obtain ⟨_, _, hev⟩ := step_globalGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32LeU hev
  have hf1 : (boolToU32 (decide (g1 5 ≤ 1)) != 0) = false := by simp [hg1CntGt1, boolToU32]
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hf1 hev
  -- Step 2: grow check is false
  obtain ⟨_, _, hev⟩ := step_globalGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32LtU hev
  obtain ⟨_, _, hev⟩ := step_globalGet hev
  obtain ⟨_, _, hev⟩ := step_globalGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32ShrU hev
  obtain ⟨_, _, hev⟩ := step_i32GtU hev
  obtain ⟨_, _, hev⟩ := step_i32And hev
  have hf2 : ((boolToU32 (decide (g1 40 < 1048575)) &&&
      boolToU32 (decide (g1 40 >>> (1 &&& 31) < g1 5))) != 0) = false := by
    rw [boolToU32_and, boolToU32_ne_zero]
    have h1 : (1 : UInt32) &&& 31 = 1 := by decide
    have h2 : (1048575 : UInt32) = 0xFFFFF := by decide
    rw [h1, h2]
    cases hb1 : decide (g1 40 < 0xFFFFF)
    · rfl
    · cases hb2 : decide (g1 40 >>> 1 < g1 5)
      · rfl
      · exfalso; exact hnoGrow ⟨of_decide_eq_true hb1, of_decide_eq_true hb2⟩
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hf2 hev
  -- Step 3: `mask := g1 40`, `name := m1[declAddr did + 4]`, `slot := chkNameHash m1 name &&& mask`, `probes := 0`
  obtain ⟨_, _, hev⟩ := step_globalGet hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 2 by decide, ↓reduceIte] at hev; rw [hl0] at hev
  have henv222 : envM 213 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := by
    rw [h222]; rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, hp222, _, hc222, ht222, hev⟩ :=
    step_call henv222 decode_chk_decl_addr hev
  simp only [popArgs] at hp222; cases hp222
  simp only [List.nil_append] at hc222
  obtain ⟨_, hs222, hg222, hm222⟩ := eval_chk_decl_addr_any hc222
  rw [hs222] at ht222; simp only [takeResults] at ht222; cases ht222
  rw [hg222, hm222] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Add hev
  obtain ⟨_, eaN, _, heaN, hev⟩ := step_i32Load hev
  have heaNEq : eaN = declAddr did + 4 := by rw [effectiveAddr_zero] at heaN; exact Option.some.inj heaN.symm
  rw [heaNEq, hdName] at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  have henv223 : envM 214 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_name_hash } := by
    rw [h223]; rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, hp223, _, hc223, ht223, hev⟩ :=
    step_call henv223 decode_chk_name_hash hev
  simp only [popArgs] at hp223; cases hp223
  simp only [List.nil_append] at hc223
  obtain ⟨_, hs223, hg223, hm223⟩ := eval_chk_name_hash_any hc223
  rw [hs223] at ht223; simp only [takeResults] at ht223; cases ht223
  rw [hg223, hm223] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_iff_eq, show (2 : Nat) ≠ 1 by decide, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, hev⟩ := step_i32And hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  -- Step 4: Enter `.block [.loop envInsertLoop]`
  obtain ⟨_, _, cb, stB, _, _, hblk, hrestB⟩ := step_block hev
  obtain ⟨fl, _, cl, stL, _, _, hloop, hrestL⟩ := step_loop_head hblk
  have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
    rw [h4]; rfl
  -- If the loop did NOT return `.ret`, the block exits normally and `$env_insert` returns `[0]`, contradicting `hstk`!
  have hretL : cl = .ret ∧ takeResults 1 stL.stack = some [res] ∧ stL = st' := by
    rcases hrestL with ⟨rfl, hnil⟩ | ⟨hne, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := step_nil hnil
      -- Block exits normally -> executes `set_error; i32.const 0`, returning `[0]`!
      rcases hrestB with ⟨_, htail⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
      · exfalso
        obtain ⟨_, _, htail⟩ := step_i32Const htail
        obtain ⟨_, _, htail⟩ := step_localGet htail
        obtain ⟨_, _, htail⟩ := step_localGet htail
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, htail⟩ := step_call henv4 decode_set_error htail
        obtain ⟨_, _, htail⟩ := step_i32Const htail
        obtain ⟨rfl, rfl⟩ := step_nil htail
        have h0r : (0 : UInt32) = res := by simpa [takeResults] using hstk
        exact absurd h0r.symm hresNe0
      · cases h1
      · cases h1
      · cases h1
    · rcases hrestB with ⟨h1, _⟩ | ⟨rfl, htail⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact absurd h1 hne
      · exfalso
        obtain ⟨_, _, htail⟩ := step_i32Const htail
        obtain ⟨_, _, htail⟩ := step_localGet htail
        obtain ⟨_, _, htail⟩ := step_localGet htail
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, htail⟩ := step_call henv4 decode_set_error htail
        obtain ⟨_, _, htail⟩ := step_i32Const htail
        obtain ⟨rfl, rfl⟩ := step_nil htail
        have h0r : (0 : UInt32) = res := by simpa [takeResults] using hstk
        exact absurd h0r.symm hresNe0
      · cases hc <;> cases ‹_›
      · exact ⟨rfl, hstk, rfl⟩
  obtain ⟨hcl, hstkL, hstEq⟩ := hretL
  have hg1_40 : g1 40 = g 40 := by rw [hg1Eq]; simp [setAt]
  have hmaskLe : (g1 40).toNat ≤ 0x1FFFFF := by rw [hg1_40]; exact A.env_mask_bound
  have hstartLe : (chkNameHash m1 d.name &&& g1 40).toNat ≤ (g1 40).toNat := by
    rw [UInt32.toNat_and]; exact Nat.and_le_right
  obtain ⟨j, _, hjM, hprev, hj0, hstM2, hgL⟩ := eval_env_insert_loop h4 h222 hstartLe hmaskLe
    (did := did) (dname := d.name) (mask := g1 40) (startSlot := chkNameHash m1 d.name &&& g1 40) (k := 0)
    rfl rfl rfl rfl rfl (Nat.zero_le _) hloop ⟨hcl, hstkL, hresNe0⟩
  rw [hstEq, hm2'] at hstM2
  rw [hstEq, hg2'] at hgL
  -- Now construct `ArenaValid m2 g2 (d :: env) []`!
  -- Memory agreement between `m` and `m2`:
  -- `m1` differs from `m` ONLY in `[declAddr did, declAddr did + 64)`,
  -- and `m2` differs from `m1` ONLY in `[envHtAddr slot*, envHtAddr slot* + 4)`.
  let m2 := st'.mem
  let slotStar := probeSlot (chkNameHash m1 d.name &&& g1 40) (g1 40) j
  change m1.store32 (envHtAddr slotStar) did = some m2 at hstM2
  have hslotStarLe : slotStar.toNat ≤ 0x1FFFFF :=
    Nat.le_trans (probeSlot_le _ _ hstartLe j) hmaskLe
  have hslotStarAddr := envHtAddr_toNat slotStar hslotStarLe
  have hdidAddr := declAddr_toNat did hdidLt
  have hnoWrapStar : (envHtAddr slotStar).toNat + 4 ≤ 2 ^ 32 := by omega
  have hm2Size : m2.sizeBytes = m.sizeBytes := by
    have h12 : m2.sizeBytes = m1.sizeBytes := by
      unfold ByteMem.store32 at hstM2
      split at hstM2
      · simpa using congrArg ByteMem.sizeBytes (Option.some.inj hstM2).symm
      · cases hstM2
    rw [h12, hm1Size]
  have hstarLo : 0x34800000 ≤ (envHtAddr slotStar).toNat := by omega
  have hstarHi : (envHtAddr slotStar).toNat + 4 ≤ 0x35000000 := by omega
  -- Agreement on `[0x2C, 0x32800000)` (everything below Decl Arena: Names, Levels, Level HT, Expr Arena)
  have hbelowDecl : memAgreeOn m m2 0x2C 0x32800000 := by
    intro a h1 h2
    have h12 : m1.read8 a = m.read8 a := hm1Agree a (Or.inl (by omega))
    have h23 : m2.read8 a = m1.read8 a := ByteMem.read8_store32_disjoint hstM2 hnoWrapStar (Or.inl (by omega))
    rw [h23, h12]
  refine ⟨hgL, hbelowDecl, ?_⟩
  rw [hgL]
  change ∃ A2 : ArenaValid m2 g1 (d :: env) [],
    A2.lvlValid = A.lvlValid ∧ A2.denoteLevel = A.denoteLevel ∧
    A2.exprValid = A.exprValid ∧ A2.denoteExpr = A.denoteExpr
  -- Agreement on `[0x35000000, 0x62800000)` (Sort L1, InferCache, lvl_has_param, lctx, expr_has_lp)
  have haboveEnvHt : memAgreeOn m m2 0x35000000 0x62800000 := by
    intro a h1 h2
    have h12 : m1.read8 a = m.read8 a := hm1Agree a (Or.inr (by unfold declMaxEntries at hdidLt; omega))
    have h23 : m2.read8 a = m1.read8 a := ByteMem.read8_store32_disjoint hstM2 hnoWrapStar (Or.inr (by omega))
    rw [h23, h12]
  have hbelowDecl12 : memAgreeOn m1 m2 0x2C 0x32800000 := by
    intro a h1 h2
    exact (ByteMem.read8_store32_disjoint hstM2 hnoWrapStar (Or.inl (by omega))).symm
  -- Helper reads from `hbelowDecl` and `haboveEnvHt`
  have hlvlRead : ∀ l off : UInt32, l.toNat < Kernel.levelMaxEntries → off.toNat ≤ 12 →
      m2.read32 (levelAddr l + off) = m.read32 (levelAddr l + off) := by
    intro l off hl hoff
    have ha := levelAddr_toNat l hl
    have hsum : (levelAddr l + off).toNat = 0x05000000 + l.toNat * 16 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold Kernel.levelMaxEntries at hl; omega
    exact (read32_eq_of_memAgreeOn hbelowDecl (by omega) (by unfold Kernel.levelMaxEntries at hl; omega)
      (by unfold Kernel.levelMaxEntries at hl; omega)).symm
  have hexprRead : ∀ e off : UInt32, e.toNat < exprMaxEntries → off.toNat ≤ 28 →
      m2.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := by
    intro e off he hoff
    have ha := exprAddr_toNat e he
    have hsum : (exprAddr e + off).toNat = 0x06800000 + e.toNat * 32 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold exprMaxEntries at he; omega
    exact (read32_eq_of_memAgreeOn hbelowDecl (by omega) (by unfold exprMaxEntries at he; omega)
      (by unfold exprMaxEntries at he; omega)).symm
  have hdeclReadOther : ∀ d' off : UInt32, d'.toNat < declMaxEntries → d' ≠ did → off.toNat ≤ 28 →
      m2.read32 (declAddr d' + off) = m.read32 (declAddr d' + off) := by
    intro d' off hd' hne hoff
    have ha := declAddr_toNat d' hd'
    have hsum : (declAddr d' + off).toNat = 0x32800000 + d'.toNat * 64 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold declMaxEntries at hd'; omega
    have hneNat : d'.toNat ≠ did.toNat := fun h => hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    have hdisj : (declAddr d' + off).toNat + 4 ≤ (declAddr did).toNat ∨
                 (declAddr did).toNat + 64 ≤ (declAddr d' + off).toNat := by omega
    have hm1eq : m1.read32 (declAddr d' + off) = m.read32 (declAddr d' + off) := by
      apply ByteMem.read32_eq_of_read8_eq
      · exact hm1Agree _ (by omega)
      · have h1 : (declAddr d' + off + 1).toNat = (declAddr d' + off).toNat + 1 := by
          rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; unfold declMaxEntries at hd'; omega
        exact hm1Agree _ (by omega)
      · have h2 : (declAddr d' + off + 2).toNat = (declAddr d' + off).toNat + 2 := by
          rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; unfold declMaxEntries at hd'; omega
        exact hm1Agree _ (by omega)
      · have h3 : (declAddr d' + off + 3).toNat = (declAddr d' + off).toNat + 3 := by
          rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; unfold declMaxEntries at hd'; omega
        exact hm1Agree _ (by omega)
    have hm2eq : m2.read32 (declAddr d' + off) = m1.read32 (declAddr d' + off) :=
      ByteMem.read32_store32_disjoint hstM2 hnoWrapStar (by unfold declMaxEntries at hd'; omega)
        (Or.inr (by unfold declMaxEntries at hd'; omega))
    rw [hm2eq, hm1eq]
  have hdeclReadDid : ∀ off : UInt32, off.toNat ≤ 28 →
      m2.read32 (declAddr did + off) = m1.read32 (declAddr did + off) := by
    intro off hoff
    have hsum : (declAddr did + off).toNat = 0x32800000 + did.toNat * 64 + off.toNat := by
      rw [UInt32.toNat_add, hdidAddr]; unfold declMaxEntries at hdidLt; omega
    exact ByteMem.read32_store32_disjoint hstM2 hnoWrapStar (by unfold declMaxEntries at hdidLt; omega)
      (Or.inr (by unfold declMaxEntries at hdidLt; omega))
  have henvHtReadOther : ∀ slot : UInt32, slot.toNat ≤ 0x1FFFFF → slot ≠ slotStar →
      m2.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) := by
    intro slot hs hne
    have ha := envHtAddr_toNat slot hs
    have hneNat : slot.toNat ≠ slotStar.toNat := fun h => hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    have hm2eq : m2.read32 (envHtAddr slot) = m1.read32 (envHtAddr slot) :=
      ByteMem.read32_store32_disjoint hstM2 hnoWrapStar (by omega) (by omega)
    have hm1eq : m1.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) := by
      apply ByteMem.read32_eq_of_read8_eq
      · exact hm1Agree _ (Or.inr (by unfold declMaxEntries at hdidLt; omega))
      · have h1 : (envHtAddr slot + 1).toNat = (envHtAddr slot).toNat + 1 := by
          rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
        exact hm1Agree _ (Or.inr (by unfold declMaxEntries at hdidLt; omega))
      · have h2 : (envHtAddr slot + 2).toNat = (envHtAddr slot).toNat + 2 := by
          rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; omega
        exact hm1Agree _ (Or.inr (by unfold declMaxEntries at hdidLt; omega))
      · have h3 : (envHtAddr slot + 3).toNat = (envHtAddr slot).toNat + 3 := by
          rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; omega
        exact hm1Agree _ (Or.inr (by unfold declMaxEntries at hdidLt; omega))
    rw [hm2eq, hm1eq]
  have hstarVal : m2.read32 (envHtAddr slotStar) = did :=
    ByteMem.read32_store32_same hstM2 hnoWrapStar
  have hnameHashEq : ∀ name : UInt32, name.toNat < 2097151 → chkNameHash m2 name = chkNameHash m name := by
    intro name hname
    unfold chkNameHash
    have hsh : (name <<< 4).toNat = name.toNat * 16 := by
      rw [UInt32.toNat_shiftLeft]
      have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
      rw [h4, Nat.shiftLeft_eq]; omega
    have ha : ((0x0200000C : UInt32) + (name <<< 4)).toNat = 0x0200000C + name.toNat * 16 := by
      rw [UInt32.toNat_add, hsh]
      have hb : (0x0200000C : UInt32).toNat = 0x0200000C := by decide
      rw [hb]; omega
    rw [(read32_eq_of_memAgreeOn hbelowDecl (by omega) (by omega) (by omega)).symm]
  have hnameHash1 : chkNameHash m1 d.name = chkNameHash m d.name := by
    unfold chkNameHash
    have hsh : (d.name <<< 4).toNat = d.name.toNat * 16 := by
      rw [UInt32.toNat_shiftLeft]
      have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
      rw [h4, Nat.shiftLeft_eq]; omega
    have ha : ((0x0200000C : UInt32) + (d.name <<< 4)).toNat = 0x0200000C + d.name.toNat * 16 := by
      rw [UInt32.toNat_add, hsh]
      have hb : (0x0200000C : UInt32).toNat = 0x0200000C := by decide
      rw [hb]; omega
    have hm1eq : m1.read32 ((0x0200000C : UInt32) + (d.name <<< 4)) = m.read32 ((0x0200000C : UInt32) + (d.name <<< 4)) := by
      apply ByteMem.read32_eq_of_read8_eq
      · exact hm1Agree _ (Or.inl (by omega))
      · have h1 : ((0x0200000C : UInt32) + (d.name <<< 4) + 1).toNat = ((0x0200000C : UInt32) + (d.name <<< 4)).toNat + 1 := by
          rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
        exact hm1Agree _ (Or.inl (by omega))
      · have h2 : ((0x0200000C : UInt32) + (d.name <<< 4) + 2).toNat = ((0x0200000C : UInt32) + (d.name <<< 4)).toNat + 2 := by
          rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; omega
        exact hm1Agree _ (Or.inl (by omega))
      · have h3 : ((0x0200000C : UInt32) + (d.name <<< 4) + 3).toNat = ((0x0200000C : UInt32) + (d.name <<< 4)).toNat + 3 := by
          rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; omega
        exact hm1Agree _ (Or.inl (by omega))
    rw [hm1eq]
  -- Globals helper
  have hg1_2 : g1 2 = g 2 := by rw [hg1Eq]; simp [setAt]
  have hg1_6 : g1 6 = g 6 := by rw [hg1Eq]; simp [setAt]
  have hg1_7 : g1 7 = g 7 := by rw [hg1Eq]; simp [setAt]
  have hg1_11 : g1 11 = g 11 := by rw [hg1Eq]; simp [setAt]
  have hg1_12 : g1 12 = g 12 := by rw [hg1Eq]; simp [setAt]
  have hg1_14 : g1 14 = g 14 := by rw [hg1Eq]; simp [setAt]
  have hg1_18 : g1 18 = g 18 := by rw [hg1Eq]; simp [setAt]
  have hg1_41 : g1 41 = g 41 := by rw [hg1Eq]; simp [setAt]
  have hctxEq : ∀ e : UInt32, e.toNat < exprMaxEntries → r2CtxForKey m2 g1 e = r2CtxForKey m g e := by
    intro e he
    have h28 := hexprRead e 28 he (by decide)
    have h20 := hexprRead e 20 he (by decide)
    have hr2c : m2.read32 0x2C = m.read32 0x2C := (read32_eq_of_memAgreeOn hbelowDecl (by decide) (by decide) (by decide)).symm
    have hr30 : m2.read32 0x30 = m.read32 0x30 := (read32_eq_of_memAgreeOn hbelowDecl (by decide) (by decide) (by decide)).symm
    have hr34 : m2.read32 0x34 = m.read32 0x34 := (read32_eq_of_memAgreeOn hbelowDecl (by decide) (by decide) (by decide)).symm
    unfold r2CtxForKey r2CtxKey
    rw [hg1_6, hg1_7, hg1_11, h28, h20, hr2c, hr30, hr34]
    by_cases h0 : (g 6 == 0) = true
    · simp [h0]
    · simp only [h0]
      by_cases hmf : ((m.read32 (exprAddr e + 28) >>> 1) != 0) = true
      · simp only [hmf, ↓reduceIte]
        by_cases hle : m.read32 (exprAddr e + 28) >>> 1 ≤ g 6
        · simp only [hle, ↓reduceIte]
          have hmfLe : (m.read32 (exprAddr e + 28) >>> 1).toNat ≤ Kernel.lctxMaxEntries :=
            Nat.le_trans (UInt32.le_iff_toNat_le.mp hle) A.lctx_sp_bound
          have hsh : ((m.read32 (exprAddr e + 28) >>> 1) <<< 2).toNat =
              (m.read32 (exprAddr e + 28) >>> 1).toNat * 4 := by
            rw [UInt32.toNat_shiftLeft]; have h2 : (2 : UInt32).toNat % 32 = 2 := by decide
            rw [h2]; unfold Kernel.lctxMaxEntries at hmfLe; omega
          have hga : ((0x39C00000 : UInt32) + ((m.read32 (exprAddr e + 28) >>> 1) <<< 2)).toNat =
              0x39C00000 + (m.read32 (exprAddr e + 28) >>> 1).toNat * 4 := by
            rw [UInt32.toNat_add, hsh]; have hb : (0x39C00000 : UInt32).toNat = 0x39C00000 := by decide
            rw [hb]; unfold Kernel.lctxMaxEntries at hmfLe; omega
          exact (read32_eq_of_memAgreeOn haboveEnvHt (by omega) (by unfold Kernel.lctxMaxEntries at hmfLe; omega)
            (by unfold Kernel.lctxMaxEntries at hmfLe; omega)).symm
        · simp [hle]
      · simp [hmf]
  refine ⟨{
    mem_size := by rw [hm2Size]; exact A.mem_size
    lvlValid := A.lvlValid
    denoteLevel := A.denoteLevel
    lvl_cnt_bound := by rw [hg1_2]; exact A.lvl_cnt_bound
    lvl_zero_valid := A.lvl_zero_valid
    lvl_zero_eq := A.lvl_zero_eq
    lvl_valid_lt := fun l hl => by rw [hg1_2]; exact A.lvl_valid_lt l hl
    lvl_node_spec := fun l hl => by
      have hlt : l.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
      have h0 : m2.read32 (levelAddr l) = m.read32 (levelAddr l) := by simpa using hlvlRead l 0 hlt (by decide)
      have h4 := hlvlRead l 4 hlt (by decide)
      have h8 := hlvlRead l 8 hlt (by decide)
      simpa only [h0, h4, h8] using A.lvl_node_spec l hl
    lvl_has_param := fun l hl => by
      have hlt : l.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
      have ha : ((0x37400000 : UInt32) + l).toNat = 0x37400000 + l.toNat := by
        rw [UInt32.toNat_add]; have hb : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
        rw [hb]; unfold Kernel.levelMaxEntries at hlt; omega
      have hr : m2.read8 ((0x37400000 : UInt32) + l) = m.read8 ((0x37400000 : UInt32) + l) :=
        (haboveEnvHt _ (by omega) (by unfold Kernel.levelMaxEntries at hlt; omega)).symm
      rw [hr]; exact A.lvl_has_param l hl
    lvl_ht_mask_le := by rw [hg1_18]; exact A.lvl_ht_mask_le
    lvl_ht_sound := fun slot hs => by
      rw [hg1_18] at hs
      have hslotLe' : slot.toNat ≤ 0x1FFFFF := Nat.le_trans hs A.lvl_ht_mask_le
      have ha := lvlHtAddr_toNat slot hslotLe'
      have hr : m2.read32 (lvlHtAddr slot) = m.read32 (lvlHtAddr slot) :=
        (read32_eq_of_memAgreeOn hbelowDecl (by omega) (by omega) (by omega)).symm
      rw [hr]; exact A.lvl_ht_sound slot hs
    exprValid := A.exprValid
    denoteExpr := A.denoteExpr
    expr_valid_ne0 := A.expr_valid_ne0
    expr_valid_lt := A.expr_valid_lt
    expr_lbr_sound := fun e he => by rw [hexprRead e 24 (A.expr_valid_lt e he) (by decide)]; exact A.expr_lbr_sound e he
    expr_fvar_sound := fun e he => by rw [hexprRead e 28 (A.expr_valid_lt e he) (by decide)]; exact A.expr_fvar_sound e he
    expr_lp_sound := fun e he => by
      have hlt := A.expr_valid_lt e he
      have hsh : (e >>> 3).toNat = e.toNat / 8 := by
        rw [UInt32.toNat_shiftRight]; have h3 : (3 : UInt32).toNat % 32 = 3 := by decide
        rw [h3, Nat.shiftRight_eq_div_pow]
      have ha : ((0x62000000 : UInt32) + (e >>> 3)).toNat = 0x62000000 + e.toNat / 8 := by
        rw [UInt32.toNat_add, hsh]; have hb : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
        rw [hb]; unfold exprMaxEntries at hlt; omega
      have h12 : m1.read8 ((0x62000000 : UInt32) + (e >>> 3)) = m.read8 ((0x62000000 : UInt32) + (e >>> 3)) :=
        hm1Agree _ (Or.inr (by unfold declMaxEntries at hdidLt; unfold exprMaxEntries at hlt; omega))
      have h23 : m2.read8 ((0x62000000 : UInt32) + (e >>> 3)) = m1.read8 ((0x62000000 : UInt32) + (e >>> 3)) :=
        ByteMem.read8_store32_disjoint hstM2 hnoWrapStar (Or.inr (by unfold exprMaxEntries at hlt; omega))
      have heq : exprHasLpBit m2 e = exprHasLpBit m e := by unfold exprHasLpBit; rw [h23, h12]
      rw [heq]; exact A.expr_lp_sound e he
    expr_node_spec := fun e he => by
      have hlt := A.expr_valid_lt e he
      have h0 : m2.read32 (exprAddr e) = m.read32 (exprAddr e) := by simpa using hexprRead e 0 hlt (by decide)
      have h4 := hexprRead e 4 hlt (by decide)
      have h8 := hexprRead e 8 hlt (by decide)
      have h12 := hexprRead e 12 hlt (by decide)
      have h16 := hexprRead e 16 hlt (by decide)
      have hspec := A.expr_node_spec e he
      cases hd : A.denoteExpr e <;> simp only [hd] at hspec ⊢
      all_goals try (simpa only [h0, h4, h8, h12, h16] using hspec)
      · rcases hspec with ⟨ht, ha, hlen, hnil | ⟨hloB, hhiB, hmap⟩⟩
        · exact ⟨by rw [h0]; exact ht, by rw [h4]; exact ha, by rw [h12]; exact hlen, Or.inl (by rw [h12]; exact hnil)⟩
        · rcases hAuxDisjExpr e he _ _ hd with h0c | hhiC
          · exact ⟨by rw [h0]; exact ht, by rw [h4]; exact ha, by rw [h12]; exact hlen, Or.inl (by rw [h12]; exact h0c)⟩
          · have hlist := readU32ListFrom_eq_of_memAgreeOn hbelowDecl 0 (m.read32 (exprAddr e + 12)).toNat hloB hhiC (by decide)
            exact ⟨by rw [h0]; exact ht, by rw [h4]; exact ha, by rw [h12]; exact hlen,
                   Or.inr ⟨by rw [h8]; exact hloB, by rw [h8, h12]; exact hhiB,
                           by rw [h8, h12, ← hlist]; exact hmap⟩⟩
    sort_l1_sound := fun lvl hlvl hv => by
      have ha := sortL1Addr_toNat lvl hlvl
      have h0 : m2.read32 (sortL1Addr lvl) = m.read32 (sortL1Addr lvl) :=
        (read32_eq_of_memAgreeOn haboveEnvHt (by omega) (by omega) (by omega)).symm
      have h4a : (sortL1Addr lvl + 4).toNat = 0x35201800 + lvl.toNat * 8 + 4 := by
        rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
      have h4 : m2.read32 (sortL1Addr lvl + 4) = m.read32 (sortL1Addr lvl + 4) :=
        (read32_eq_of_memAgreeOn haboveEnvHt (by omega) (by omega) (by omega)).symm
      dsimp only; rw [h0, h4, hg1_14]
      exact A.sort_l1_sound lvl hlvl hv
    lctx_sp_bound := by rw [hg1_6]; exact A.lctx_sp_bound
    lctx_sound := fun id hne hle => by
      rw [hg1_6] at hle
      have hid : id.toNat ≤ Kernel.lctxMaxEntries := Nat.le_trans (UInt32.le_iff_toNat_le.mp hle) A.lctx_sp_bound
      have ha := lctxAddr_toNat id hid
      have hr : m2.read32 (lctxAddr id) = m.read32 (lctxAddr id) :=
        (read32_eq_of_memAgreeOn haboveEnvHt (by omega) (by unfold Kernel.lctxMaxEntries at hid; omega)
          (by unfold Kernel.lctxMaxEntries at hid; omega)).symm
      rw [hr]; exact A.lctx_sound id hne hle
    decl_cnt_bound := hg1CntBound
    env_mask_bound := hmaskLe
    env_ht_sound := fun slot hs => by
      rw [hg1_40] at hs
      dsimp only
      by_cases hstar : slot = slotStar
      · subst hstar
        rw [hstarVal]
        intro _
        refine ⟨hdidLt, d, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hdeclReadDid 4 (by decide), hdName]; unfold VEnv.find?; simp
        · rw [hdeclReadDid 4 (by decide), hdName]
        · rw [hdeclReadDid 12 (by decide), hdLpLen]
        · rw [hdeclReadDid 8 (by decide)]
          rcases hdLpList with h0 | ⟨hloD, hhiD, hlistD⟩
          · exact Or.inl h0
          · have hlist := readU32ListFrom_eq_of_memAgreeOn hbelowDecl12 0 d.lparams.length hloD hhiD (by decide)
            exact Or.inr ⟨hloD, by omega, by rw [← hlist]; exact hlistD⟩
        · rw [hdeclReadDid 16 (by decide)]; exact hdTyV
        · rw [hdeclReadDid 16 (by decide)]; exact hdTyD
      · rw [henvHtReadOther slot (Nat.le_trans hs A.env_mask_bound) hstar]
        intro hne
        have hneDid : m.read32 (envHtAddr slot) ≠ did := hdidFreshSlot slot hs
        obtain ⟨hdlt, d', hfind, hdn, hdlp, hdlpL, hdtV, hdtD⟩ := A.env_ht_sound slot hs hne
        have h4 := hdeclReadOther _ 4 hdlt hneDid (by decide)
        have h8 := hdeclReadOther _ 8 hdlt hneDid (by decide)
        have h12 := hdeclReadOther _ 12 hdlt hneDid (by decide)
        have h16 := hdeclReadOther _ 16 hdlt hneDid (by decide)
        have hfindCons : VEnv.find? (d :: env) (m.read32 (declAddr (m.read32 (envHtAddr slot)) + 4)) = some d' := by
          unfold VEnv.find? at hfreshName hfind ⊢; simp only [List.find?_cons]
          by_cases heq : (d.name == m.read32 (declAddr (m.read32 (envHtAddr slot)) + 4)) = true
          · have hnm : d.name = m.read32 (declAddr (m.read32 (envHtAddr slot)) + 4) := eq_of_beq heq
            rw [← hnm] at hfind; rw [hfind] at hfreshName; cases hfreshName
          · simp [heq, hfind]
        refine ⟨hdlt, d', by rw [h4]; exact hfindCons,
                by rw [h4]; exact hdn, by rw [h12]; exact hdlp, ?_,
                by rw [h16]; exact hdtV, by rw [h16]; exact hdtD⟩
        rcases hdlpL with h0 | ⟨hloD, hhiD, hlistD⟩
        · exact Or.inl h0
        · rcases hAuxDisjDecl slot hs hne with h0d | hhiD'
          · exact Or.inl (by omega)
          · have hlist := readU32ListFrom_eq_of_memAgreeOn hbelowDecl 0 d'.lparams.length hloD (by omega) (by decide)
            exact Or.inr ⟨by rw [h8]; exact hloD, by rw [h8]; exact hhiD, by rw [h8, ← hlist]; exact hlistD⟩
    env_ht_complete := fun name hname => by
      rw [hg1_40, hnameHashEq name hname]
      refine ⟨fun hle => absurd hle hg1CntGt1, fun d' hd' => ?_⟩
      by_cases hsame : name = d.name
      · subst hsame
        refine ⟨j, by rw [← hg1_40]; exact hjM, ?_, ?_, fun t ht => ?_⟩
        · have hslotEq : probeSlot (chkNameHash m d.name &&& g 40) (g 40) j = slotStar := by
            simp only [slotStar, hnameHash1, hg1_40]
          rw [hslotEq, hstarVal]; exact hdidNe0
        · have hslotEq : probeSlot (chkNameHash m d.name &&& g 40) (g 40) j = slotStar := by
            simp only [slotStar, hnameHash1, hg1_40]
          rw [hslotEq, hstarVal, hdeclReadDid 4 (by decide), hdName]
        · have hslotEq : probeSlot (chkNameHash m d.name &&& g 40) (g 40) t =
              probeSlot (chkNameHash m1 d.name &&& g1 40) (g1 40) t := by
            simp only [hnameHash1, hg1_40]
          have hneStar : probeSlot (chkNameHash m1 d.name &&& g1 40) (g1 40) t ≠ slotStar := by
            intro heq
            have h0 : m1.read32 (envHtAddr slotStar) = 0 := hj0
            rw [← heq] at h0
            exact hprev t (Nat.zero_le _) ht h0
          have htLe : (probeSlot (chkNameHash m1 d.name &&& g1 40) (g1 40) t).toNat ≤ 0x1FFFFF :=
            Nat.le_trans (probeSlot_le _ _ hstartLe t) hmaskLe
          rw [hslotEq, henvHtReadOther _ htLe hneStar]
          -- `m.read32 (envHtAddr _) = m1.read32 (envHtAddr _)` since `envHt` is outside `declAddr did`
          have hm1eq : m1.read32 (envHtAddr (probeSlot (chkNameHash m1 d.name &&& g1 40) (g1 40) t)) =
                       m.read32 (envHtAddr (probeSlot (chkNameHash m1 d.name &&& g1 40) (g1 40) t)) := by
            have ha := envHtAddr_toNat _ htLe
            apply ByteMem.read32_eq_of_read8_eq
            · exact hm1Agree _ (Or.inr (by unfold declMaxEntries at hdidLt; omega))
            · have h1 : (envHtAddr (probeSlot (chkNameHash m1 d.name &&& g1 40) (g1 40) t) + 1).toNat =
                  (envHtAddr (probeSlot (chkNameHash m1 d.name &&& g1 40) (g1 40) t)).toNat + 1 := by
                rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
              exact hm1Agree _ (Or.inr (by unfold declMaxEntries at hdidLt; omega))
            · have h2 : (envHtAddr (probeSlot (chkNameHash m1 d.name &&& g1 40) (g1 40) t) + 2).toNat =
                  (envHtAddr (probeSlot (chkNameHash m1 d.name &&& g1 40) (g1 40) t)).toNat + 2 := by
                rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; omega
              exact hm1Agree _ (Or.inr (by unfold declMaxEntries at hdidLt; omega))
            · have h3 : (envHtAddr (probeSlot (chkNameHash m1 d.name &&& g1 40) (g1 40) t) + 3).toNat =
                  (envHtAddr (probeSlot (chkNameHash m1 d.name &&& g1 40) (g1 40) t)).toNat + 3 := by
                rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; omega
              exact hm1Agree _ (Or.inr (by unfold declMaxEntries at hdidLt; omega))
          rw [← hm1eq]; exact hprev t (Nat.zero_le _) ht
      · -- `name ≠ d.name`: `VEnv.find? env name = some d'`, use `A.env_ht_complete`!
        have hfindEnv : VEnv.find? env name = some d' := by
          unfold VEnv.find? at hd' ⊢; simp only [List.find?_cons] at hd'
          have hneB : (d.name == name) = false := beq_false_of_ne (Ne.symm hsame)
          rw [hneB] at hd'; exact hd'
        obtain ⟨k', hk', hne', hdn', hprev'⟩ := (A.env_ht_complete name hname).2 d' hfindEnv
        have hstart' : (chkNameHash m name &&& g 40).toNat ≤ (g 40).toNat := by
          rw [UInt32.toNat_and]; exact Nat.and_le_right
        have hslotNeStar : ∀ t : Nat, t ≤ k' → probeSlot (chkNameHash m name &&& g 40) (g 40) t ≠ slotStar := by
          intro t ht heq
          have hnz : m.read32 (envHtAddr (probeSlot (chkNameHash m name &&& g 40) (g 40) t)) ≠ 0 := by
            by_cases htk : t = k'
            · subst htk; exact hne'
            · exact hprev' t (by omega)
          have hm1Star : m1.read32 (envHtAddr slotStar) = m.read32 (envHtAddr slotStar) := by
            apply ByteMem.read32_eq_of_read8_eq
            · exact hm1Agree _ (Or.inr (by unfold declMaxEntries at hdidLt; omega))
            · have h1 : (envHtAddr slotStar + 1).toNat = (envHtAddr slotStar).toNat + 1 := by
                rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
              exact hm1Agree _ (Or.inr (by unfold declMaxEntries at hdidLt; omega))
            · have h2 : (envHtAddr slotStar + 2).toNat = (envHtAddr slotStar).toNat + 2 := by
                rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; omega
              exact hm1Agree _ (Or.inr (by unfold declMaxEntries at hdidLt; omega))
            · have h3 : (envHtAddr slotStar + 3).toNat = (envHtAddr slotStar).toNat + 3 := by
                rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; omega
              exact hm1Agree _ (Or.inr (by unfold declMaxEntries at hdidLt; omega))
          rw [heq, ← hm1Star, hj0] at hnz; exact hnz rfl
        have hkSlotLe : (probeSlot (chkNameHash m name &&& g 40) (g 40) k').toNat ≤ 0x1FFFFF :=
          Nat.le_trans (probeSlot_le _ _ hstart' k') A.env_mask_bound
        have hdid'Eq := henvHtReadOther _ hkSlotLe (hslotNeStar k' (Nat.le_refl _))
        have hdid'Lt : (m.read32 (envHtAddr (probeSlot (chkNameHash m name &&& g 40) (g 40) k'))).toNat < declMaxEntries :=
          (A.env_ht_sound _ (probeSlot_le _ _ hstart' k') hne').1
        have hdid'Ne : m.read32 (envHtAddr (probeSlot (chkNameHash m name &&& g 40) (g 40) k')) ≠ did :=
          hdidFreshSlot _ (probeSlot_le _ _ hstart' k')
        refine ⟨k', hk', by rw [hdid'Eq]; exact hne', ?_, fun t ht => ?_⟩
        · rw [hdid'Eq, hdeclReadOther _ 4 hdid'Lt hdid'Ne (by decide)]; exact hdn'
        · have htSlotLe : (probeSlot (chkNameHash m name &&& g 40) (g 40) t).toNat ≤ 0x1FFFFF :=
            Nat.le_trans (probeSlot_le _ _ hstart' t) A.env_mask_bound
          rw [henvHtReadOther _ htSlotLe (hslotNeStar t (Nat.le_of_lt ht))]; exact hprev' t ht
    infer_cache_sound := fun s hs => by
      have ha : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
        rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
        have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
        have hb : (0x36000000 : UInt32).toNat = 0x36000000 := by decide
        rw [h4, hb]; omega
      have hr0 : m2.read32 ((0x36000000 : UInt32) + (s <<< 4)) = m.read32 ((0x36000000 : UInt32) + (s <<< 4)) :=
        (read32_eq_of_memAgreeOn haboveEnvHt (by omega) (by omega) (by omega)).symm
      have hr4 : m2.read32 ((0x36000000 : UInt32) + (s <<< 4) + 4) = m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 4) := by
        have h4 : ((0x36000000 : UInt32) + (s <<< 4) + 4).toNat = 0x36000000 + s.toNat * 16 + 4 := by
          rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
        exact (read32_eq_of_memAgreeOn haboveEnvHt (by omega) (by omega) (by omega)).symm
      have hr8 : m2.read32 ((0x36000000 : UInt32) + (s <<< 4) + 8) = m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 8) := by
        have h8 : ((0x36000000 : UInt32) + (s <<< 4) + 8).toNat = 0x36000000 + s.toNat * 16 + 8 := by
          rw [UInt32.toNat_add, ha]; have : (8 : UInt32).toNat = 8 := rfl; omega
        exact (read32_eq_of_memAgreeOn haboveEnvHt (by omega) (by omega) (by omega)).symm
      have hr12 : m2.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12) = m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12) := by
        have h12 : ((0x36000000 : UInt32) + (s <<< 4) + 12).toNat = 0x36000000 + s.toNat * 16 + 12 := by
          rw [UInt32.toNat_add, ha]; have : (12 : UInt32).toNat = 12 := rfl; omega
        exact (read32_eq_of_memAgreeOn haboveEnvHt (by omega) (by omega) (by omega)).symm
      dsimp only
      intro heV hep hlk hflag htyNe
      rw [hr0] at heV hlk
      have hepc : cacheEpochValid g1 (m2.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) =
                  cacheEpochValid g (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) := by
        unfold cacheEpochValid; rw [hg1_11, hg1_12, hr12]
      rw [hepc] at hep
      rw [hr4, hctxEq _ (A.expr_valid_lt _ heV)] at hlk
      rw [hr8, hg1_41] at hflag
      rw [hr8] at htyNe
      rw [hr0, hr8]
      obtain ⟨hv, ht⟩ := A.infer_cache_sound s hs heV hep hlk hflag htyNe
      exact ⟨hv, hasType_weaken_env hfreshName ht⟩
  }, rfl, rfl, rfl, rfl⟩

/-- `byteExecRaw` wrapper for `eval_env_insert_preserves_arena`. -/
theorem env_insert_preserves_arena
    {envM : ModuleEnv} (h4 : envM 4 = verticalEnv 4) (h222 : envM 213 = verticalEnv 213) (h223 : envM 214 = verticalEnv 214)
    {f : Nat} {m m1 m2 : ByteMem} {g g1 g2 : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {did : UInt32} {d : VDecl}
    (hdidNe0 : did ≠ 0) (hdidLt : did.toNat < declMaxEntries)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ did)
    (hfreshName : VEnv.find? env d.name = none)
    (hnameLt : d.name.toNat < 2097151)
    (hm1Size : m1.sizeBytes = m.sizeBytes)
    (hm1Agree : ∀ a : UInt32, a.toNat < (declAddr did).toNat ∨ (declAddr did).toNat + 64 ≤ a.toNat →
      m1.read8 a = m.read8 a)
    (hdName : m1.read32 (declAddr did + 4) = d.name)
    (hdLpLen : (m1.read32 (declAddr did + 12)).toNat = d.lparams.length)
    (hdLpList : d.lparams.length = 0 ∨
      (0x2C ≤ (m1.read32 (declAddr did + 8)).toNat ∧
       (m1.read32 (declAddr did + 8)).toNat + d.lparams.length * 4 ≤ 0x32800000 ∧
       readU32ListFrom m1 (m1.read32 (declAddr did + 8)) 0 d.lparams.length = d.lparams))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdTyV : A.exprValid (m1.read32 (declAddr did + 16)))
    (hdTyD : A.denoteExpr (m1.read32 (declAddr did + 16)) = d.type)
    (hg1Eq : g1 = setAt g 5 (did + 1))
    (hg1CntGt1 : ¬(g1 5 ≤ 1))
    (hg1CntBound : (g1 5).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g1 40 < 0xFFFFF ∧ g1 5 > g1 40 >>> 1))
    {res : UInt32} (hresNe0 : res ≠ 0)
    (hExec : byteExecRaw envM f rawBody_env_insert [did] g1 m1 = some ([res], g2, m2)) :
    g2 = g1 ∧
    memAgreeOn m m2 0x2C 0x32800000 ∧
    ∃ A2 : ArenaValid m2 g2 (d :: env) [],
      A2.lvlValid = A.lvlValid ∧ A2.denoteLevel = A.denoteLevel ∧
      A2.exprValid = A.exprValid ∧ A2.denoteExpr = A.denoteExpr := by
  obtain ⟨c, st', hc, hev, hstk, hg2', hm2'⟩ := byteExecRaw_inv decode_env_insert hExec
  rw [← hg2', ← hm2']
  exact eval_env_insert_preserves_arena h4 h222 h223 A hdidNe0 hdidLt hdidFreshSlot hfreshName hnameLt
    hm1Size hm1Agree hdName hdLpLen hdLpList hAuxDisjExpr hAuxDisjDecl hdTyV hdTyD
    hg1Eq hg1CntGt1 hg1CntBound hnoGrow hc hresNe0 hev (by simp [hstk, takeResults])

end Proofs.VerticalF2Entry
