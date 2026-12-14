import Proofs.VerifyProfile.DefEqLeafDischarge

/-!
  `Proofs.VerifyProfile.DefEqSpineHelpers` — Wave 28 Track A2:
  Pure semantic `stripMdataExpr` / `peelAppN` helpers, Pigeonhole spine-length bound
  (`peelAppN_lt_max`), and refined `$r2_strip_mdata` (`spec_189`, 27B) on `verifyKernelEnv`.
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec Proofs.VerticalF3
open Proofs.CoreDttSound

/-- Pure semantic MData-stripping on `VExpr`. -/
def stripMdataExpr : VExpr → VExpr
  | .mdata inn => stripMdataExpr inn
  | e => e

theorem stripMdataExpr_defEq {env lctx} (e : VExpr) :
    Spec.IsDefEq env lctx e (stripMdataExpr e) := by
  induction e with
  | mdata inn ih => exact Spec.IsDefEq.trans (Spec.IsDefEq.mdata inn) ih
  | _ => exact Spec.IsDefEq.refl _

theorem stripMdataExpr_size_le (e : VExpr) : sizeOf (stripMdataExpr e) ≤ sizeOf e := by
  induction e with
  | mdata inn ih => simp only [stripMdataExpr, VExpr.mdata.sizeOf_spec]; omega
  | _ => exact Nat.le_refl _

theorem stripMdataExpr_of_tag_ne11 {e : VExpr} (h : e.tag ≠ 11) : stripMdataExpr e = e := by
  cases e <;> simp_all [stripMdataExpr, VExpr.tag]

/-- Pure semantic `k`-step `App`-spine peeling on `VExpr`. -/
def peelAppN : Nat → VExpr → Option VExpr
  | 0, e => some e
  | k + 1, .app fn _ => peelAppN k (stripMdataExpr fn)
  | _ + 1, _ => none

theorem peelAppN_append_one : ∀ {k : Nat} {e fn arg : VExpr},
    peelAppN k e = some (.app fn arg) → peelAppN (k + 1) e = some (stripMdataExpr fn)
  | 0, _, _, _, h => by simp only [peelAppN, Option.some.injEq] at h; subst h; rfl
  | k + 1, .app f _, fn, arg, h => peelAppN_append_one (k := k) h
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .lam _ _ _ _, _, _, h | _ + 1, .forallE _ _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .litNat _ _ _, _, _, h | _ + 1, .litStr _, _, _, h
  | _ + 1, .proj _ _ _, _, _, h | _ + 1, .mdata _, _, _, h => by cases h

/-- Refined `$r2_strip_mdata` (`spec_189`, 27B) returning `r` with `A.denoteExpr r = stripMdataExpr (A.denoteExpr e)`. -/
theorem v_call_r2_strip_mdata_sem {env : VEnv} {n : Nat} {m : ByteMem} {g : Nat → UInt32} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e : UInt32} (heV : A.exprValid e) {locs rest is Q}
    (hk : ∀ r : UInt32, A.exprValid r → A.denoteExpr r = stripMdataExpr (A.denoteExpr e) →
      PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g, m, r :: rest⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_strip_mdata :: is) ⟨locs, g, m, e :: rest⟩ Q := by
  let Qcal : CtrlPred := fun c st' => (c = .normal ∨ c = .ret) →
    st'.mem = m ∧ st'.globals = g ∧ ∀ r, takeResults 1 st'.stack = some [r] →
      A.exprValid r ∧ A.denoteExpr r = stripMdataExpr (A.denoteExpr e)
  refine pwpn_call_step_le (Qcallee := Qcal) (show GeneratedVerify.verifyKernelEnv FuncId.r2_strip_mdata = some spec_189 from v_h189)
    (fun b hb => Option.some.inj (hb.symm.trans Proofs.WhnfDefEqSound.decode_r2_strip_mdata)) rfl ?_ ?_
  · unfold Proofs.WhnfDefEqSound.r2StripMdataInstrs; apply pwpn_block
    let LoopInv : StatePred := fun s =>
      s.mem = m ∧ s.globals = g ∧ s.stack = [] ∧ A.exprValid (s.locals 0) ∧
      stripMdataExpr (A.denoteExpr (s.locals 0)) = stripMdataExpr (A.denoteExpr e)
    refine pwpn_loop LoopInv ⟨rfl, rfl, rfl, heV, rfl⟩ fun s hInv => ?_
    rcases s with ⟨lS, gS, mS, stkS⟩; obtain ⟨hmS, hgS, hstkS, h0V, h0St⟩ := hInv
    dsimp only at hmS hgS hstkS h0V h0St; subst mS gS stkS
    apply pwpn_localGet; refine v_call_expr_tag A h0V ?_; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_brIf
    · intro hne11
      have htNe : (A.denoteExpr (lS 0)).tag ≠ 11 := bne_iff_ne.mp (by cases hb : ((A.denoteExpr (lS 0)).tag != 11) <;> simp [hb, boolToU32] at hne11 ⊢)
      apply pwpn_localGet; apply pwpn_nil; intro _; refine ⟨rfl, rfl, fun r hr => ?_⟩
      simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
      exact ⟨h0V, by rw [← stripMdataExpr_of_tag_ne11 htNe, h0St]⟩
    · intro hneF
      have ht11 : (A.denoteExpr (lS 0)).tag = 11 := Classical.byContradiction fun hne => by
        have hbt : ((A.denoteExpr (lS 0)).tag != 11) = true := bne_iff_ne.mpr hne; simp [hbt, boolToU32] at hneF
      have hns := A.expr_node_spec (lS 0) h0V
      have ⟨hinnV, heMd⟩ : A.exprValid (m.read32 (exprAddr (lS 0) + 4)) ∧
          A.denoteExpr (lS 0) = .mdata (A.denoteExpr (m.read32 (exprAddr (lS 0) + 4))) := by
        cases hd : A.denoteExpr (lS 0) with
        | mdata _ => rw [hd] at hns; exact ⟨hns.2.1, by rw [hns.2.2]⟩
        | bvar _ | fvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ =>
          rw [hd] at ht11; cases ht11
      apply pwpn_localGet; refine v_call_expr_a A h0V ?_; apply pwpn_localSet; apply pwpn_br
      exact ⟨rfl, rfl, rfl, by simp [setAt, hinnV], by simp only [setAt, beq_self_eq_true, ↓reduceIte]; rw [← h0St, heMd]; rfl⟩
  · intro cb resSt hcb hPost rv hrv
    obtain ⟨hm, hg, hres⟩ := hPost hcb
    cases hstk : resSt.stack with
    | nil => rw [hstk] at hrv; cases hrv
    | cons r _ =>
      rw [hstk, show spec_189.numResults = 1 from rfl] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv
      rw [hm, hg]; obtain ⟨hrV, hrD⟩ := hres r (by simp [hstk, takeResults]); exact hk r hrV hrD

theorem denote_tag4_app {m g env lctx} (A : ArenaValid m g env lctx) {e : UInt32}
    (heV : A.exprValid e) (ht4 : (A.denoteExpr e).tag = 4) :
    A.exprValid (m.read32 (exprAddr e + 4)) ∧ A.exprValid (m.read32 (exprAddr e + 8)) ∧
    A.denoteExpr e = .app (A.denoteExpr (m.read32 (exprAddr e + 4))) (A.denoteExpr (m.read32 (exprAddr e + 8))) := by
  have hns := A.expr_node_spec e heV
  cases hd : A.denoteExpr e with
  | app _ _ => rw [hd] at hns; exact ⟨hns.2.1, hns.2.2.2.1, by rw [hns.2.2.1, hns.2.2.2.2]⟩
  | bvar _ | fvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ =>
    rw [hd] at ht4; cases ht4

/-- Pigeonhole bound on a strictly size-decreasing chain of `A.exprValid` pointers:
    its length is `< exprMaxEntries < 2^32`. -/
private theorem nodup_lt_length_le : ∀ (N : Nat) (L : List Nat), L.Nodup → (∀ x ∈ L, x < N) → L.length ≤ N
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => absurd (hlt x (List.Mem.head _)) (Nat.not_lt_zero _)
  | N + 1, L, hnd, hlt => by
    let L' := L.filter (· != N)
    have hnd' : L'.Nodup := List.Pairwise.filter _ hnd
    have hlt' : ∀ x ∈ L', x < N := fun x hx => by
      have ⟨hxL, hne⟩ := List.mem_filter.mp hx
      have := hlt x hxL; have : x ≠ N := bne_iff_ne.mp hne; omega
    have hlen' : L'.length ≤ N := nodup_lt_length_le N L' hnd' hlt'
    have hcnt : L.length ≤ L'.length + 1 := by
      clear hlt hnd' hlt' hlen'; induction L with
      | nil => simp [L']
      | cons a tl ih =>
        have ⟨ha, hndt⟩ := List.nodup_cons.mp hnd
        by_cases haN : a = N
        · subst haN
          have hflt : tl.filter (· != a) = tl := List.filter_eq_self.mpr fun x hx => bne_iff_ne.mpr (fun h => ha (h ▸ hx))
          simp [L', hflt]
        · have hb : (a != N) = true := bne_iff_ne.mpr haN
          have := ih hndt; simp only [L', List.filter_cons, hb, ↓reduceIte, List.length_cons] at this ⊢; omega
    omega

theorem valid_chain_lt_max {m g env lctx} (A : ArenaValid m g env lctx)
    (L : List UInt32) (hval : ∀ x ∈ L, A.exprValid x) (hnd : L.Nodup) : L.length ≤ exprMaxEntries := by
  have hndN : (L.map UInt32.toNat).Nodup := List.Pairwise.map UInt32.toNat (fun _ _ hne heq => hne (UInt32.toNat_inj.mp heq)) hnd
  have hle := nodup_lt_length_le exprMaxEntries (L.map UInt32.toNat) hndN fun n hn => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn; exact A.expr_valid_lt x (hval x hx)
  simpa [List.length_map] using hle

end Proofs.VerifyProfile
