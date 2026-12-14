import Proofs.VerifyProfile.WhnfAuxDischarge

/-!
  `Proofs.VerifyProfile.WhnfBetaHelpers` — Wave 28 Track A2:
  Pure mathematical batch-beta substitution lemmas (`liftBVars_of_lbr_le`,
  `instantiateRevClosed_append_closed`, `isDefEq_batch_beta_step`) and
  SPA-pop / Lam-denote helpers for `WhnfBetaDischarge`.
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec Proofs.VerticalF3
open Proofs.CoreDttSound Proofs.WhnfDefEqSound

theorem dec_128_we :
    Decode.decodeBody spec_128.rawBytes =
      some ⟨0, [.i32Const 0x06800018, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

-- =============================================================================
-- 1. Pure Mathematical Batch-Beta Lemma (`instantiateRevClosed_append_closed`)
-- =============================================================================

theorem liftBVars_of_lbr_le : ∀ (e : VExpr) (s d : Nat), e.looseBVarRange ≤ s → e.liftBVars s d = e
  | .bvar idx, s, _, h => by
    simp [VExpr.looseBVarRange] at h
    have hns : ¬ (s ≤ idx) := by omega
    simp [VExpr.liftBVars, hns]
  | .fvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .litNat _ _ _, _, _, _ | .litStr _, _, _, _ => rfl
  | .app f a, s, d, h => by
    simp only [VExpr.looseBVarRange, Nat.max_le] at h
    simp [VExpr.liftBVars, liftBVars_of_lbr_le f s d h.1, liftBVars_of_lbr_le a s d h.2]
  | .lam _ dm bd _, s, d, h => by
    simp only [VExpr.looseBVarRange, Nat.max_le] at h
    simp [VExpr.liftBVars, liftBVars_of_lbr_le dm s d h.1, liftBVars_of_lbr_le bd (s + 1) d (by omega)]
  | .forallE _ dm bd _, s, d, h => by
    simp only [VExpr.looseBVarRange, Nat.max_le] at h
    simp [VExpr.liftBVars, liftBVars_of_lbr_le dm s d h.1, liftBVars_of_lbr_le bd (s + 1) d (by omega)]
  | .letE _ ty v bd, s, d, h => by
    simp only [VExpr.looseBVarRange, Nat.max_le] at h
    simp [VExpr.liftBVars, liftBVars_of_lbr_le ty s d h.1.1, liftBVars_of_lbr_le v s d h.1.2, liftBVars_of_lbr_le bd (s + 1) d (by omega)]
  | .proj _ _ inn, s, d, h => by simp [VExpr.liftBVars, liftBVars_of_lbr_le inn s d h]
  | .mdata inn, s, d, h => by simp [VExpr.liftBVars, liftBVars_of_lbr_le inn s d h]

theorem instantiateRevClosed_append_closed (pushed : List VExpr) (a : VExpr)
    (hpClosed : ∀ x ∈ pushed, x.looseBVarRange = 0) (haClosed : a.looseBVarRange = 0) :
    ∀ (e : VExpr) (d : Nat),
      VExpr.instantiateRevClosed (pushed ++ [a]) d e =
        VExpr.instantiate1At a d (VExpr.instantiateRevClosed pushed (d + 1) e)
  | .bvar idx, d => by
    unfold VExpr.instantiateRevClosed
    by_cases hlt : idx < d
    · have hlt1 : idx < d + 1 := by omega
      simp [hlt, hlt1, VExpr.instantiate1At]
    · by_cases heq : idx = d
      · subst heq
        have h1 : idx < idx + 1 := Nat.lt_succ_self idx
        have hlen : 0 < (pushed ++ [a]).length := by simp
        simp only [Nat.lt_irrefl, ↓reduceIte, h1, Nat.sub_self, hlen, ↓reduceDIte,
          VExpr.instantiate1At, liftBVars_of_lbr_le a 0 idx (by omega)]
        simp
      · have hgt : ¬ (idx < d + 1) := by omega
        have hsub : idx - d = (idx - (d + 1)) + 1 := by omega
        simp only [hlt, ↓reduceIte, hgt]
        by_cases hk : idx - (d + 1) < pushed.length
        · have hk1 : idx - d < (pushed ++ [a]).length := by simp; omega
          simp only [hk, hk1, ↓reduceDIte]
          have hpos : (pushed ++ [a]).length - 1 - (idx - d) = pushed.length - 1 - (idx - (d + 1)) := by simp; omega
          have helem : (pushed ++ [a])[(pushed ++ [a]).length - 1 - (idx - d)]'(by omega) =
              pushed[pushed.length - 1 - (idx - (d + 1))]'(by omega) := by
            simp only [hpos]; exact List.getElem_append_left (by omega)
          rw [helem]
          have hx0 : (pushed[pushed.length - 1 - (idx - (d + 1))]'(by omega)).looseBVarRange = 0 :=
            hpClosed _ (List.getElem_mem _)
          exact (VExpr.instantiate1At_of_lbr_le a _ d (by omega)).symm
        · have hk1 : ¬ (idx - d < (pushed ++ [a]).length) := by simp; omega
          simp only [hk, hk1, ↓reduceDIte, VExpr.instantiate1At]
          have h1 : ¬ (idx - pushed.length < d) := by omega
          have h2 : idx - pushed.length ≠ d := by omega
          simp only [h1, h2, ↓reduceIte, List.length_append, List.length_singleton]
          exact congrArg VExpr.bvar (by omega)
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .litNat _ _ _, _ | .litStr _, _ => rfl
  | .app f x, d => by
    simp [VExpr.instantiateRevClosed, VExpr.instantiate1At,
      instantiateRevClosed_append_closed pushed a hpClosed haClosed f d,
      instantiateRevClosed_append_closed pushed a hpClosed haClosed x d]
  | .lam _ dm bd _, d => by
    simp [VExpr.instantiateRevClosed, VExpr.instantiate1At,
      instantiateRevClosed_append_closed pushed a hpClosed haClosed dm d,
      instantiateRevClosed_append_closed pushed a hpClosed haClosed bd (d + 1)]
  | .forallE _ dm bd _, d => by
    simp [VExpr.instantiateRevClosed, VExpr.instantiate1At,
      instantiateRevClosed_append_closed pushed a hpClosed haClosed dm d,
      instantiateRevClosed_append_closed pushed a hpClosed haClosed bd (d + 1)]
  | .letE _ ty v bd, d => by
    simp [VExpr.instantiateRevClosed, VExpr.instantiate1At,
      instantiateRevClosed_append_closed pushed a hpClosed haClosed ty d,
      instantiateRevClosed_append_closed pushed a hpClosed haClosed v d,
      instantiateRevClosed_append_closed pushed a hpClosed haClosed bd (d + 1)]
  | .proj _ _ inn, d => by
    simp [VExpr.instantiateRevClosed, VExpr.instantiate1At,
      instantiateRevClosed_append_closed pushed a hpClosed haClosed inn d]
  | .mdata inn, d => by
    simp [VExpr.instantiateRevClosed, VExpr.instantiate1At,
      instantiateRevClosed_append_closed pushed a hpClosed haClosed inn d]

theorem instantiateRevClosed_nil : ∀ (e : VExpr) (d : Nat), VExpr.instantiateRevClosed [] d e = e
  | .bvar idx, d => by
    unfold VExpr.instantiateRevClosed
    by_cases hlt : idx < d
    · simp [hlt]
    · simp [hlt]
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .litNat _ _ _, _ | .litStr _, _ => rfl
  | .app f x, d => by simp [VExpr.instantiateRevClosed, instantiateRevClosed_nil f d, instantiateRevClosed_nil x d]
  | .lam _ dm bd _, d => by simp [VExpr.instantiateRevClosed, instantiateRevClosed_nil dm d, instantiateRevClosed_nil bd (d + 1)]
  | .forallE _ dm bd _, d => by simp [VExpr.instantiateRevClosed, instantiateRevClosed_nil dm d, instantiateRevClosed_nil bd (d + 1)]
  | .letE _ ty v bd, d => by simp [VExpr.instantiateRevClosed, instantiateRevClosed_nil ty d, instantiateRevClosed_nil v d, instantiateRevClosed_nil bd (d + 1)]
  | .proj _ _ inn, d => by simp [VExpr.instantiateRevClosed, instantiateRevClosed_nil inn d]
  | .mdata inn, d => by simp [VExpr.instantiateRevClosed, instantiateRevClosed_nil inn d]

theorem isDefEq_batch_beta_step {env lctx} {pushed : List VExpr} {nm : VName} {dom bd a : VExpr} {bi : UInt32}
    (hpClosed : ∀ x ∈ pushed, x.looseBVarRange = 0) (haClosed : a.looseBVarRange = 0) :
    Spec.IsDefEq env lctx
      (.app (VExpr.instantiateRevClosed pushed 0 (.lam nm dom bd bi)) a)
      (VExpr.instantiateRevClosed (pushed ++ [a]) 0 bd) := by
  simp only [VExpr.instantiateRevClosed]
  rw [instantiateRevClosed_append_closed pushed a hpClosed haClosed bd 0]
  exact Spec.IsDefEq.beta nm _ _ a bi

-- =============================================================================
-- 2. SPA-Pop and Lam-Denote Helpers
-- =============================================================================

theorem spa_pop1 {m g env lctx} {A : ArenaValid m g env lctx}
    {baseSp : UInt32} {a : VExpr} {tl : List VExpr}
    (hSpa : SpaArgsLayout A baseSp (g 9) (a :: tl)) :
    (g 9 - 4).toNat = (g 9).toNat - 4 ∧
    A.exprValid (m.read32 (g 9 - 4)) ∧ A.denoteExpr (m.read32 (g 9 - 4)) = a ∧
    ∀ {m1 g1} (A1 : ArenaValid m1 g1 env lctx),
      A1.exprValid = A.exprValid → A1.denoteExpr = A.denoteExpr →
      (∀ x : UInt32, baseSp.toNat ≤ x.toNat → x.toNat < (g 9).toNat → m1.read8 x = m.read8 x) →
      g1 9 = g 9 - 4 → SpaArgsLayout A1 baseSp (g1 9) tl := by
  obtain ⟨hLe, hDiff, hLen, hSlots⟩ := hSpa
  simp only [List.length_cons] at hDiff hLen
  have hSub4 : (g 9 - 4).toNat = (g 9).toNat - 4 := by
    rw [UInt32.toNat_sub_of_le (g 9) 4 (UInt32.le_iff_toNat_le.mpr (by rw [show (4 : UInt32).toNat = 4 from rfl]; omega)), show (4 : UInt32).toNat = 4 from rfl]
  obtain ⟨_, haV, haD⟩ := hSlots 0 a (by simp)
  have haAddr : g 9 - (UInt32.ofNat 1 <<< 2) = g 9 - 4 := by rw [show (UInt32.ofNat 1 <<< 2) = (4 : UInt32) by decide]
  rw [haAddr] at haV haD
  refine ⟨hSub4, haV, haD, fun {m1 g1} A1 hEV1 hDE1 hAgree hg9 => ?_⟩
  rw [hg9]; refine ⟨by omega, by omega, by omega, fun k v hk => ?_⟩
  obtain ⟨hpNe, hpV, hpD⟩ := hSlots (k + 1) v (by simpa using hk)
  have hkLt : k < tl.length := (List.getElem?_eq_some_iff.mp hk).1
  have hsh1 : (UInt32.ofNat (k + 1) <<< 2).toNat = (k + 1) * 4 := by
    rw [UInt32.toNat_shiftLeft, show (2 : UInt32).toNat % 32 = 2 by decide, UInt32.toNat_ofNat', Nat.shiftLeft_eq]; omega
  have hsh2 : (UInt32.ofNat (k + 2) <<< 2).toNat = (k + 2) * 4 := by
    rw [UInt32.toNat_shiftLeft, show (2 : UInt32).toNat % 32 = 2 by decide, UInt32.toNat_ofNat', Nat.shiftLeft_eq]; omega
  have hle1 : (UInt32.ofNat (k + 1) <<< 2) ≤ g 9 - 4 := UInt32.le_iff_toNat_le.mpr (by rw [hsh1, hSub4]; omega)
  have hle2 : (UInt32.ofNat (k + 2) <<< 2) ≤ g 9 := UInt32.le_iff_toNat_le.mpr (by rw [hsh2]; omega)
  have hOff : (g 9 - (4 : UInt32)) - (UInt32.ofNat (k + 1) <<< 2) = g 9 - (UInt32.ofNat (k + 2) <<< 2) := by
    apply UInt32.toNat_inj.mp; rw [UInt32.toNat_sub_of_le _ _ hle1, UInt32.toNat_sub_of_le _ _ hle2, hSub4, hsh1, hsh2]; omega
  have hReadEq : m1.read32 (g 9 - (UInt32.ofNat (k + 2) <<< 2)) = m.read32 (g 9 - (UInt32.ofNat (k + 2) <<< 2)) := by
    have hSubNat : (g 9 - (UInt32.ofNat (k + 2) <<< 2)).toNat = (g 9).toNat - (k + 2) * 4 := by rw [UInt32.toNat_sub_of_le _ _ hle2, hsh2]
    have hlt2 : (g 9).toNat < 2 ^ 32 := (g 9).toNat_lt
    exact ByteMem.read32_eq_of_read8_eq
      (hAgree _ (by rw [hSubNat]; omega) (by rw [hSubNat]; omega))
      (hAgree _ (by rw [UInt32.toNat_add, hSubNat, show (1 : UInt32).toNat = 1 from rfl]; omega)
                (by rw [UInt32.toNat_add, hSubNat, show (1 : UInt32).toNat = 1 from rfl]; omega))
      (hAgree _ (by rw [UInt32.toNat_add, hSubNat, show (2 : UInt32).toNat = 2 from rfl]; omega)
                (by rw [UInt32.toNat_add, hSubNat, show (2 : UInt32).toNat = 2 from rfl]; omega))
      (hAgree _ (by rw [UInt32.toNat_add, hSubNat, show (3 : UInt32).toNat = 3 from rfl]; omega)
                (by rw [UInt32.toNat_add, hSubNat, show (3 : UInt32).toNat = 3 from rfl]; omega))
  rw [hOff, hReadEq, hEV1, hDE1]; exact ⟨hpNe, hpV, hpD⟩

theorem denote_tag5_lam {m g env lctx} (A : ArenaValid m g env lctx) {e : UInt32}
    (heV : A.exprValid e) (ht5 : (A.denoteExpr e).tag = 5) :
    A.exprValid (m.read32 (exprAddr e + 12)) ∧
    ∃ nm dom bi, A.denoteExpr e = .lam nm dom (A.denoteExpr (m.read32 (exprAddr e + 12))) bi := by
  have hns := A.expr_node_spec e heV
  cases hd : A.denoteExpr e with
  | lam nm dom bd bi => rw [hd] at hns; exact ⟨hns.2.2.2.2.1, nm, dom, bi, by rw [hns.2.2.2.2.2.1]⟩
  | bvar _ | fvar _ | sort _ | const _ _ | app _ _ | forallE _ _ _ _ | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ =>
    rw [hd] at ht5; cases ht5

end Proofs.VerifyProfile
