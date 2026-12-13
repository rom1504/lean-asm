import Proofs.WhnfDefEqSound.DefEqCachedPwpn

/-!
  `Proofs.WhnfDefEqSound.DefEqLeafPwpn` — Wave 27 Track A3:
  Real-bytecode `PWPn` discharges on `Generated.All.allKernelEnv` for:
  1. `$r2_levels_equiv` (`spec_178`, 91 bytes) — discharged down to `LevelIsEquivPwpn`.
  2. `$r2_def_eq_leaf` (`spec_193`, 75 bytes) — `BVar` (tag 0) and non-leaf (`-1`) discharged
     with zero hypotheses; `Sort` (tag 2) reduced to `LevelIsEquivPwpn`; `LitNat`/`LitStr`
     (tags 8/9) reduced to `NatBeqPwpn` / `StrEqPwpn`.
-/

namespace Proofs.WhnfDefEqSound

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec Proofs.VerticalF3
open Proofs.CoreDttSound

-- =============================================================================
-- 1. Elementary Leaf Callee Contracts (`$r2_level_is_equiv`, `$nat_beq`, `$r2_str_eq`)
-- =============================================================================

/-- Read-only fuel-indexed `PWPn` contract for `$r2_level_is_equiv` (`spec_177`). -/
def LevelIsEquivPwpn (env : VEnv) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx) {l1 l2 : UInt32}
    (_ : A.lvlValid l1) (_ : A.lvlValid l2) {locs rest is Q},
    (∀ r : UInt32, (r ≠ 0 → VLevel.isEquiv (A.denoteLevel l1) (A.denoteLevel l2)) →
      PWPn allKernelEnv n is ⟨locs, g, m, r :: rest⟩ Q) →
    PWPn allKernelEnv n (.call FuncId.r2_level_is_equiv :: is) ⟨locs, g, m, l2 :: l1 :: rest⟩ Q

/-- Fuel-indexed `PWPn` contract for `$nat_beq` (tag 8 `LitNat` leaf comparison). -/
def NatBeqPwpn (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ {e1 e2 : UInt32} (_ : A.exprValid e1) (_ : A.exprValid e2)
      (_ : (A.denoteExpr e1).tag = 8) (_ : (A.denoteExpr e2).tag = 8) {locs rest is Q},
      (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
        (r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) →
        PWPn allKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) →
      PWPn allKernelEnv n (.call FuncId.nat_beq :: is) ⟨locs, g, m, e2 :: e1 :: rest⟩ Q

/-- Fuel-indexed `PWPn` contract for `$r2_str_eq` (tag 9 `LitStr` leaf comparison). -/
def StrEqPwpn (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ {e1 e2 : UInt32} (_ : A.exprValid e1) (_ : A.exprValid e2)
      (_ : (A.denoteExpr e1).tag = 9) (_ : (A.denoteExpr e2).tag = 9) {locs rest is Q},
      (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
        (r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) →
        PWPn allKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) →
      PWPn allKernelEnv n (.call FuncId.r2_str_eq :: is)
        ⟨locs, g, m, m.read32 (exprAddr e2 + 4) :: m.read32 (exprAddr e1 + 4) :: rest⟩ Q

set_option maxRecDepth 8192 in
private theorem allKernelEnv_178 : allKernelEnv FuncId.r2_levels_equiv = some spec_178 := rfl
set_option maxRecDepth 8192 in
private theorem allKernelEnv_193 : allKernelEnv FuncId.r2_def_eq_leaf = some spec_193 := rfl
private theorem spec193_raw : spec_193 = { numParams := 3, numResults := 1, rawBytes := rawBody_r2_def_eq_leaf } := rfl

-- =============================================================================
-- 2. Discharged Real-Bytecode `PWPn` for `$r2_levels_equiv` (`spec_178`, 91 bytes)
-- =============================================================================

private theorem listEquiv_of_pw {m : ByteMem} {g : Nat → UInt32} {env lctx} (A : ArenaValid m g env lctx)
    {off1 off2 : UInt32} (lim k : Nat) (hk : k ≤ lim)
    (h : ∀ j, k ≤ j → j < lim →
      VLevel.isEquiv (A.denoteLevel (m.read32 (off1 + (UInt32.ofNat j <<< 2))))
                     (A.denoteLevel (m.read32 (off2 + (UInt32.ofNat j <<< 2))))) :
    VLevel.listEquiv ((readU32ListFrom m off1 k lim).map A.denoteLevel)
                     ((readU32ListFrom m off2 k lim).map A.denoteLevel) := by
  by_cases hlt : k < lim
  · unfold readU32ListFrom
    simp only [hlt, ↓reduceDIte, List.map_cons, VLevel.listEquiv]
    exact ⟨h k (Nat.le_refl k) hlt, listEquiv_of_pw A lim (k + 1) (by omega) (fun j hj1 hj2 => h j (by omega) hj2)⟩
  · unfold readU32ListFrom
    simp [hlt, VLevel.listEquiv]
termination_by lim - k

private theorem lvlValid_of_const_slice {m : ByteMem} {g : Nat → UInt32} {env lctx} (A : ArenaValid m g env lctx)
    {off : UInt32} (lim k : Nat)
    (hAll : ∀ l ∈ readU32ListFrom m off k lim, A.lvlValid l)
    (j : Nat) (hj1 : k ≤ j) (hj2 : j < lim) : A.lvlValid (m.read32 (off + (UInt32.ofNat j <<< 2))) := by
  have hlt : k < lim := by omega
  rw [readU32ListFrom] at hAll; simp only [hlt, ↓reduceDIte] at hAll
  by_cases hjk : j = k
  · subst hjk; exact hAll _ (List.Mem.head _)
  · exact lvlValid_of_const_slice A lim (k + 1) (fun l hl => hAll l (List.Mem.tail _ hl)) j (by omega) hj2
termination_by lim - k

/-- **Discharged `$r2_levels_equiv` (`spec_178`, 91 bytes)** directly from `allKernelEnv` bytecode,
    requiring ONLY `LevelIsEquivPwpn` for unequal level pointers. -/
theorem pwpn_call_r2_levels_equiv {env : VEnv} {n : Nat}
    (hLvl : LevelIsEquivPwpn env n)
    {m : ByteMem} {g : Nat → UInt32} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {e1 e2 c1 c2} {ls1 ls2 : List VLevel}
    (h1V : A.exprValid e1) (h2V : A.exprValid e2)
    (hd1 : A.denoteExpr e1 = .const c1 ls1) (hd2 : A.denoteExpr e2 = .const c2 ls2)
    (hAll1 : ∀ l ∈ readU32ListFrom m (m.read32 (exprAddr e1 + 8)) 0 (m.read32 (exprAddr e1 + 12)).toNat, A.lvlValid l)
    (hAll2 : ∀ l ∈ readU32ListFrom m (m.read32 (exprAddr e2 + 8)) 0 (m.read32 (exprAddr e2 + 12)).toNat, A.lvlValid l)
    {locs rest is Q}
    (hk : ∀ r : UInt32, (r ≠ 0 → VLevel.listEquiv ls1 ls2) →
      PWPn allKernelEnv n is ⟨locs, g, m, r :: rest⟩ Q) :
    PWPn allKernelEnv n (.call FuncId.r2_levels_equiv :: is)
      ⟨locs, g, m, m.read32 (exprAddr e2 + 12) :: m.read32 (exprAddr e2 + 8) ::
                   m.read32 (exprAddr e1 + 12) :: m.read32 (exprAddr e1 + 8) :: rest⟩ Q := by
  let off1 := m.read32 (exprAddr e1 + 8); let len1 := m.read32 (exprAddr e1 + 12)
  let off2 := m.read32 (exprAddr e2 + 8); let len2 := m.read32 (exprAddr e2 + 12)
  have hns1 := A.expr_node_spec e1 h1V; rw [hd1] at hns1
  have hns2 := A.expr_node_spec e2 h2V; rw [hd2] at hns2
  obtain ⟨_, _, hlen1, hmap1⟩ := hns1
  obtain ⟨_, _, hlen2, hmap2⟩ := hns2
  let Qcal : CtrlPred := fun c st' => (c = .normal ∨ c = .ret) →
    st'.mem = m ∧ st'.globals = g ∧ ∀ r, takeResults 1 st'.stack = some [r] → (r ≠ 0 → VLevel.listEquiv ls1 ls2)
  refine pwpn_call_step_le (Qcallee := Qcal) allKernelEnv_178
    (fun b hb => Option.some.inj (hb.symm.trans decode_r2_levels_equiv)) rfl ?_ ?_
  · unfold r2LevelsEquivInstrs
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Ne; apply pwpn_ifElse
    · intro _; apply pwpn_i32Const; apply pwpn_ret
      intro _; refine ⟨rfl, rfl, fun r hr hne => ?_⟩
      simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; exact absurd hr.symm hne
    · intro hlenEqF
      have hlenEq : len1 = len2 := Classical.byContradiction fun hne => by
        simp [initLocals, len1, len2, bne_iff_ne.mpr hne, boolToU32] at hlenEqF
      apply pwpn_nil; apply pwpn_i32Const; apply pwpn_localSet; apply pwpn_block
      let LoopInv : StatePred := fun s =>
        s.mem = m ∧ s.globals = g ∧ s.stack = [] ∧
        s.locals 0 = off1 ∧ s.locals 1 = len1 ∧ s.locals 2 = off2 ∧
        (s.locals 4).toNat ≤ len1.toNat ∧
        (∀ j, j < (s.locals 4).toNat →
          VLevel.isEquiv (A.denoteLevel (m.read32 (off1 + (UInt32.ofNat j <<< 2))))
                         (A.denoteLevel (m.read32 (off2 + (UInt32.ofNat j <<< 2)))))
      refine pwpn_loop LoopInv
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [setAt], fun j hj => by simp [setAt] at hj⟩ fun s hInv => ?_
      rcases s with ⟨lS, gS, mS, stkS⟩
      obtain ⟨hmS, hgS, hstkS, h0S, h1S, h2S, h4Le, hPw⟩ := hInv
      dsimp only at hmS hgS hstkS h0S h1S h2S h4Le hPw; subst mS gS stkS
      apply pwpn_localGet; apply pwpn_localGet; rw [h1S]; apply pwpn_i32GeU; apply pwpn_brIf
      · intro hge
        have h4Ge : len1.toNat ≤ (lS 4).toNat := by
          have hdec : decide (lS 4 ≥ len1) = true := by
            cases hb : decide (lS 4 ≥ len1) <;> simp [hb, boolToU32] at hge ⊢
          exact UInt32.le_iff_toNat_le.mp (of_decide_eq_true hdec)
        have h4Eq : (lS 4).toNat = len1.toNat := by omega
        apply pwpn_i32Const; apply pwpn_nil
        intro _; refine ⟨rfl, rfl, fun r hr _ => ?_⟩
        by_cases h0 : len1.toNat = 0
        · have hls1 : ls1 = [] := List.eq_nil_of_length_eq_zero (by rw [hlen1]; exact h0)
          have hls2 : ls2 = [] := List.eq_nil_of_length_eq_zero (by rw [hlen2]; change len2.toNat = 0; rw [← hlenEq]; exact h0)
          rw [hls1, hls2]; trivial
        · obtain ⟨_, _, hm1⟩ := hmap1.resolve_left h0
          obtain ⟨_, _, hm2⟩ := hmap2.resolve_left (by change len2.toNat ≠ 0; rw [← hlenEq]; exact h0)
          rw [← hm1, ← hm2]
          change VLevel.listEquiv ((readU32ListFrom m off1 0 len1.toNat).map A.denoteLevel)
                                  ((readU32ListFrom m off2 0 len2.toNat).map A.denoteLevel)
          rw [← hlenEq]
          exact listEquiv_of_pw A len1.toNat 0 (Nat.zero_le _) (fun j _ hj => hPw j (by omega))
      · intro hgeF
        have h4Lt : (lS 4).toNat < len1.toNat := by
          have hnot : ¬ (lS 4 ≥ len1) := fun h => by
            have hd : decide (lS 4 ≥ len1) = true := decide_eq_true h; simp [hd, boolToU32] at hgeF
          rw [ge_iff_le, UInt32.le_iff_toNat_le] at hnot; omega
        have hlenPos : len1.toNat ≠ 0 := by omega
        have h2m : ((2 : UInt32) &&& 31) = 2 := by decide
        have hidxNat : UInt32.ofNat (lS 4).toNat = lS 4 := UInt32.ofNat_toNat
        apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
        apply pwpn_i32Load; intro ea1 hea1 _; apply pwpn_localSet
        apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
        apply pwpn_i32Load; intro ea2 hea2 _; apply pwpn_localSet
        have hea1Eq : ea1 = off1 + (UInt32.ofNat (lS 4).toNat <<< 2) := by
          unfold effectiveAddr at hea1; split at hea1 <;> cases hea1
          rw [UInt32.add_comm, UInt32.add_zero, h0S, h2m, hidxNat]
        have hea2Eq : ea2 = off2 + (UInt32.ofNat (lS 4).toNat <<< 2) := by
          unfold effectiveAddr at hea2; split at hea2 <;> cases hea2
          simp only [setAt, show (2 == 5) = false from rfl, show (4 == 5) = false from rfl, Bool.false_eq_true, ↓reduceIte, h2S, h2m, hidxNat]
          rw [UInt32.add_comm, UInt32.add_zero]
        subst hea1Eq hea2Eq
        have hL1V : A.lvlValid (m.read32 (off1 + (UInt32.ofNat (lS 4).toNat <<< 2))) :=
          lvlValid_of_const_slice A len1.toNat 0 hAll1 (lS 4).toNat (Nat.zero_le _) h4Lt
        have hL2V : A.lvlValid (m.read32 (off2 + (UInt32.ofNat (lS 4).toNat <<< 2))) :=
          lvlValid_of_const_slice A len2.toNat 0 hAll2 (lS 4).toNat (Nat.zero_le _) (by rw [← hlenEq]; exact h4Lt)
        let BlockQ : CtrlPred := fun c1 st1 => match c1 with
          | .normal | .br 0 => PWPn allKernelEnv n [.i32Const 1] st1 Qcal
          | .br (d + 1) => Qcal (.br d) st1 | .ret => Qcal .ret st1
        have hStepLoop : ∀ (hEqNow : VLevel.isEquiv (A.denoteLevel (m.read32 (off1 + (UInt32.ofNat (lS 4).toNat <<< 2))))
            (A.denoteLevel (m.read32 (off2 + (UInt32.ofNat (lS 4).toNat <<< 2))))),
            PWPn allKernelEnv n [.localGet 4, .i32Const 1, .i32Add, .localSet 4, .br 0]
              ⟨setAt (setAt lS 5 (m.read32 (off1 + (UInt32.ofNat (lS 4).toNat <<< 2))))
                     6 (m.read32 (off2 + (UInt32.ofNat (lS 4).toNat <<< 2))), g, m, []⟩
              (fun c s1 => match c with
                | .normal => PWPn allKernelEnv n [] s1 BlockQ
                | .br 0 => LoopInv s1
                | .br (d + 1) => BlockQ (.br d) s1
                | .ret => BlockQ .ret s1) := by
          intro hEqNow
          apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Add; apply pwpn_localSet; apply pwpn_br
          have h4Add : (lS 4 + 1).toNat = (lS 4).toNat + 1 := by
            rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; have := len1.toNat_lt; omega
          refine ⟨rfl, rfl, rfl, by simp [setAt, h0S], by simp [setAt, h1S], by simp [setAt, h2S],
            by simp only [setAt, beq_self_eq_true, ↓reduceIte, show (4 == 6) = false from rfl, show (4 == 5) = false from rfl, Bool.false_eq_true]; omega,
            fun j hj => ?_⟩
          simp only [setAt, beq_self_eq_true, ↓reduceIte, show (4 == 6) = false from rfl, show (4 == 5) = false from rfl, Bool.false_eq_true] at hj
          by_cases hje : j = (lS 4).toNat
          · subst hje; exact hEqNow
          · exact hPw j (by omega)
        apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Ne; apply pwpn_ifElse
        · intro _
          apply pwpn_localGet; apply pwpn_localGet
          simp only [setAt, show (5 == 6) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          refine hLvl A hL1V hL2V fun r hr => ?_
          apply pwpn_i32Eqz; apply pwpn_ifElse
          · intro _; apply pwpn_i32Const; apply pwpn_ret
            intro _; refine ⟨rfl, rfl, fun r' hr' hne => ?_⟩
            simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr'; exact absurd hr'.symm hne
          · intro hrnz
            have hrNe0 : r ≠ 0 := fun h0 => by subst h0; simp [boolToU32] at hrnz
            apply pwpn_nil; apply pwpn_nil; exact hStepLoop (hr hrNe0)
        · intro heqF
          have hEqVal : m.read32 (off1 + (UInt32.ofNat (lS 4).toNat <<< 2)) =
                        m.read32 (off2 + (UInt32.ofNat (lS 4).toNat <<< 2)) := by
            simp only [setAt, show (5 == 6) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at heqF
            exact Classical.byContradiction fun hne => by simp [boolToU32, bne_iff_ne] at heqF; rw [hidxNat] at hne; exact hne heqF
          apply pwpn_nil; exact hStepLoop (by rw [hEqVal]; exact VLevel.isEquiv_refl _)
  · intro cb resSt hcb hPost rv hrv
    obtain ⟨hm, hg, hres⟩ := hPost hcb
    cases hstk : resSt.stack with
    | nil => rw [hstk] at hrv; cases hrv
    | cons r _ =>
      rw [hstk, show spec_178.numResults = 1 from rfl] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv
      rw [hm, hg]; exact hk r (hres r (by simp [hstk, takeResults]))

-- =============================================================================
-- 3. Discharged Real-Bytecode `PWPn` for `$r2_def_eq_leaf` (`spec_193`, 75 bytes)
-- =============================================================================

/-- **Discharged `$r2_def_eq_leaf` (`spec_193`, 75 bytes)** directly from `allKernelEnv` bytecode:
    - `BVar` (tag 0) and non-leaf (`-1`): 100% discharged with ZERO hypotheses!
    - `Sort` (tag 2): reduced to `LevelIsEquivPwpn`!
    - `LitNat` (tag 8) / `LitStr` (tag 9): reduced to `NatBeqPwpn` / `StrEqPwpn`! -/
theorem pwpn_call_r2_def_eq_leaf {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (hLvl : LevelIsEquivPwpn env n) (hNat : NatBeqPwpn env Inv n) (hStr : StrEqPwpn env Inv n)
    {m : ByteMem} {g : Nat → UInt32} {lctx : VLctx} (A : ArenaValid m g env lctx) (hI : Inv A)
    {e1 e2 : UInt32} (h1V : A.exprValid e1) (h2V : A.exprValid e2)
    (htagEq : (A.denoteExpr e1).tag = (A.denoteExpr e2).tag) {locs rest is Q}
    (hk : ∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
      (toInt32 r ≥ 0 → r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) →
      PWPn allKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) :
    PWPn allKernelEnv n (.call FuncId.r2_def_eq_leaf :: is)
      ⟨locs, g, m, (A.denoteExpr e1).tag :: e2 :: e1 :: rest⟩ Q := by
  have h193 : allKernelEnv FuncId.r2_def_eq_leaf = some { numParams := 3, numResults := 1, rawBytes := rawBody_r2_def_eq_leaf } :=
    by rw [allKernelEnv_193, spec193_raw]
  let Qcal : CtrlPred := fun c st' => (c = .normal ∨ c = .ret) →
    ∀ r, takeResults 1 st'.stack = some [r] →
      ∃ A' : ArenaValid st'.mem st'.globals env lctx, KnotFrame A A' ∧ Inv A' ∧
        (toInt32 r ≥ 0 → r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2))
  refine pwpn_call_step_le (Qcallee := Qcal) h193
    (fun b hb => Option.some.inj (hb.symm.trans decode_r2_def_eq_leaf)) rfl ?_ ?_
  · unfold r2DefEqLeafInstrs
    have hL0 : ∀ t, initLocals ([] ++ [e1] ++ [e2] ++ [t]) 0 = e1 := fun _ => rfl
    have hL1 : ∀ t, initLocals ([] ++ [e1] ++ [e2] ++ [t]) 1 = e2 := fun _ => rfl
    have hL2 : ∀ t, initLocals ([] ++ [e1] ++ [e2] ++ [t]) 2 = t := fun _ => rfl
    apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
    · intro ht2; rw [hL2] at ht2
      have ht2E1 : (A.denoteExpr e1).tag = 2 :=
        beq_iff_eq.mp (by cases hb : ((A.denoteExpr e1).tag == 2) <;> simp [hb, boolToU32] at ht2 ⊢)
      have ht2E2 : (A.denoteExpr e2).tag = 2 := htagEq.symm.trans ht2E1
      have hns1 := A.expr_node_spec e1 h1V; have hns2 := A.expr_node_spec e2 h2V
      cases hd1 : A.denoteExpr e1 <;> simp only [hd1, VExpr.tag] at ht2E1 hns1
      all_goals try (exfalso; revert ht2E1; decide)
      cases hd2 : A.denoteExpr e2 <;> simp only [hd2, VExpr.tag] at ht2E2 hns2
      all_goals try (exfalso; revert ht2E2; decide)
      obtain ⟨_, hu1V, hu1D⟩ := hns1; obtain ⟨_, hu2V, hu2D⟩ := hns2
      apply pwpn_localGet; rw [hL0]; refine pwpn_call_expr_a A h1V ?_
      apply pwpn_localGet; rw [hL1]; refine pwpn_call_expr_a A h2V ?_
      refine hLvl A hu1V hu2V fun r hr => ?_; apply pwpn_ret
      intro _ r' hr'; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr'; subst hr'
      exact ⟨A, KnotFrame.refl A, hI, fun _ hnz => by rw [hd1, hd2, ← hu1D, ← hu2D]; exact Spec.IsDefEq.sort (hr hnz)⟩
    · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
      · intro ht8; rw [hL2] at ht8
        have ht8E1 : (A.denoteExpr e1).tag = 8 :=
          beq_iff_eq.mp (by cases hb : ((A.denoteExpr e1).tag == 8) <;> simp [hb, boolToU32] at ht8 ⊢)
        have ht8E2 : (A.denoteExpr e2).tag = 8 := htagEq.symm.trans ht8E1
        apply pwpn_localGet; rw [hL0]; apply pwpn_localGet; rw [hL1]
        refine hNat A hI h1V h2V ht8E1 ht8E2 fun m' g' A' r hF hI' hr => ?_; apply pwpn_ret
        intro _ r' hr'; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr'; subst hr'
        exact ⟨A', hF, hI', fun _ hnz => hr hnz⟩
      · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
        · intro ht9; rw [hL2] at ht9
          have ht9E1 : (A.denoteExpr e1).tag = 9 :=
            beq_iff_eq.mp (by cases hb : ((A.denoteExpr e1).tag == 9) <;> simp [hb, boolToU32] at ht9 ⊢)
          have ht9E2 : (A.denoteExpr e2).tag = 9 := htagEq.symm.trans ht9E1
          apply pwpn_localGet; rw [hL0]; refine pwpn_call_expr_a A h1V ?_
          apply pwpn_localGet; rw [hL1]; refine pwpn_call_expr_a A h2V ?_
          refine hStr A hI h1V h2V ht9E1 ht9E2 fun m' g' A' r hF hI' hr => ?_; apply pwpn_ret
          intro _ r' hr'; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr'; subst hr'
          exact ⟨A', hF, hI', fun _ hnz => hr hnz⟩
        · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
          · intro ht0; rw [hL2] at ht0
            have ht0E1 : (A.denoteExpr e1).tag = 0 :=
              beq_iff_eq.mp (by cases hb : ((A.denoteExpr e1).tag == 0) <;> simp [hb, boolToU32] at ht0 ⊢)
            have ht0E2 : (A.denoteExpr e2).tag = 0 := htagEq.symm.trans ht0E1
            have hns1 := A.expr_node_spec e1 h1V; have hns2 := A.expr_node_spec e2 h2V
            cases hd1 : A.denoteExpr e1 <;> simp only [hd1, VExpr.tag] at ht0E1 hns1
            all_goals try (exfalso; revert ht0E1; decide)
            cases hd2 : A.denoteExpr e2 <;> simp only [hd2, VExpr.tag] at ht0E2 hns2
            all_goals try (exfalso; revert ht0E2; decide)
            apply pwpn_localGet; rw [hL0]; refine pwpn_call_expr_a A h1V ?_
            apply pwpn_localGet; rw [hL1]; refine pwpn_call_expr_a A h2V ?_
            apply pwpn_i32Eq; apply pwpn_ret
            intro _ r' hr'; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr'; subst hr'
            refine ⟨A, KnotFrame.refl A, hI, fun _ hnz => ?_⟩
            have haEq : m.read32 (exprAddr e1 + 4) = m.read32 (exprAddr e2 + 4) :=
              beq_iff_eq.mp (by cases hb : (m.read32 (exprAddr e1 + 4) == m.read32 (exprAddr e2 + 4)) <;> simp [hb, boolToU32] at hnz ⊢)
            rw [hd1, hd2, ← hns1.2, ← hns2.2, haEq]; exact Spec.IsDefEq.refl _
          · intro _; apply pwpn_nil; apply pwpn_i32Const; apply pwpn_nil
            intro _ r' hr'; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr'; subst hr'
            exact ⟨A, KnotFrame.refl A, hI, fun hge => absurd hge (by decide)⟩
  · intro cb resSt hcb hPost rv hrv
    cases hstk : resSt.stack with
    | nil => rw [hstk] at hrv; cases hrv
    | cons r _ =>
      rw [hstk] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv
      obtain ⟨A', hF, hI', hr⟩ := hPost hcb r (by simp [hstk, takeResults])
      exact hk resSt.mem resSt.globals A' r hF hI' hr

end Proofs.WhnfDefEqSound
