import Proofs.VerifyProfile.WhnfEvalHelpers
import Proofs.VerticalLeafSplit.Decode

/-!
  `Proofs.VerifyProfile.WhnfAuxDischarge` — Wave 28 Track A2:
  Real-bytecode `PWP` discharges for `WhnfEvalAuxOps` helpers on ANY `envM`
  (works on BOTH `Generated.All.allKernelEnv` and `GeneratedVerify.verifyKernelEnv`!):
  1. `r2CtxFor_pwp_discharged` (`$r2_ctx_for`, func 121, 75B) — **ZERO hypotheses**!
  2. `spaPush_pwp_discharged` (`$r2_spa_push`, func 149, 47B) — both push and overflow paths!
  3. `rebuildApp_pwp_discharged` (`$r2_rebuild_app`, func 152, 37B) — full loop over arbitrary `args`!
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec Proofs.VerticalF3
open Proofs.CoreDttSound Proofs.WhnfDefEqSound

/-- Bytecode environment for `WhnfEvalAuxOps` helper functions (`$set_error`, `$r2_ctx_get`,
    `$r2_ctx_for`, `$r2_expr_flags`, `$r2_spa_push`, `$r2_rebuild_app`).
    Satisfied by `rfl` on BOTH `allKernelEnv` and `GeneratedVerify.verifyKernelEnv`! -/
structure WhnfAuxHelperEnv (envM : ModuleEnv) : Prop where
  h4   : envM FuncId.set_error = some spec_4
  h117 : envM FuncId.r2_ctx_get = some spec_117
  h121 : envM FuncId.r2_ctx_for = some spec_121
  h129 : envM FuncId.r2_expr_flags = some spec_129
  h149 : envM FuncId.r2_spa_push = some spec_149
  h152 : envM FuncId.r2_rebuild_app = some spec_152

set_option maxRecDepth 8192 in
theorem allKernelEnv_whnfAuxHelperEnv : WhnfAuxHelperEnv allKernelEnv where
  h4 := rfl; h117 := rfl; h121 := rfl; h129 := rfl; h149 := rfl; h152 := rfl

set_option maxRecDepth 8192 in
theorem verifyKernelEnv_whnfAuxHelperEnv : WhnfAuxHelperEnv GeneratedVerify.verifyKernelEnv where
  h4 := rfl; h117 := rfl; h121 := rfl; h129 := rfl; h149 := rfl; h152 := rfl

private theorem spec117_raw : spec_117.rawBytes = rawBody_r2_ctx_get := rfl
private theorem spec121_raw : spec_121.rawBytes = rawBody_r2_ctx_for := rfl
private theorem dec_129_we : Decode.decodeBody spec_129.rawBytes = some ⟨0, [.i32Const 0x0680001C, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

-- =============================================================================
-- 1. Zero-Hypothesis `r2CtxFor_pwp_discharged` (`$r2_ctx_for`, func 121, 75B)
-- =============================================================================

private theorem r2_ctx_get_pwp {envM : ModuleEnv} {m : ByteMem} {g : Nat → UInt32} :
    PWP envM ctxGetInstrs ⟨initLocals [], g, m, []⟩
      (FuncPost (fun st1 => st1.mem = m ∧ st1.globals = g ∧ st1.stack = [r2CtxKey m g])) := by
  unfold ctxGetInstrs FuncPost
  apply pwp_globalGet; apply pwp_i32Eqz; apply pwp_ifElse
  · intro hg6
    have hg6z : (g 6 == 0) = true := by cases hb : (g 6 == 0) <;> simp [hb, boolToU32] at hg6 ⊢
    apply pwp_i32Const; apply pwp_ret
    exact ⟨Or.inr rfl, rfl, rfl, by simp [r2CtxKey, hg6z]⟩
  · intro hg6
    have hg6nz : (g 6 == 0) = false := by cases hb : (g 6 == 0) <;> simp [hb, boolToU32] at hg6 ⊢
    apply pwp_nil
    apply pwp_i32Const; apply pwp_i32Load; intro ea48 hea48 _; apply pwp_globalGet; apply pwp_i32Eq
    apply pwp_i32Const; apply pwp_i32Load; intro ea52 hea52 _; apply pwp_globalGet; apply pwp_i32Eq
    apply pwp_i32And; apply pwp_ifElse
    · intro hhit
      have h48 : ea48 = 0x30 := (effAddr_eq_we hea48).trans (UInt32.add_zero _)
      have h52 : ea52 = 0x34 := (effAddr_eq_we hea52).trans (UInt32.add_zero _)
      subst h48 h52; obtain ⟨hb1, hb2⟩ := and2_true_we hhit
      apply pwp_i32Const; apply pwp_i32Load; intro ea44 hea44 _; apply pwp_ret
      have h44 : ea44 = 0x2C := (effAddr_eq_we hea44).trans (UInt32.add_zero _); subst h44
      exact ⟨Or.inr rfl, rfl, rfl, by simp [r2CtxKey, hg6nz, hb1, hb2]⟩
    · intro hmiss
      have h48 : ea48 = 0x30 := (effAddr_eq_we hea48).trans (UInt32.add_zero _)
      have h52 : ea52 = 0x34 := (effAddr_eq_we hea52).trans (UInt32.add_zero _)
      subst h48 h52
      have hff : ((m.read32 0x30 == g 6) && (m.read32 0x34 == g 11)) = false := by
        cases hb1 : (m.read32 0x30 == g 6) <;> cases hb2 : (m.read32 0x34 == g 11) <;> simp [hb1, hb2, boolToU32] at hmiss ⊢
      apply pwp_nil; apply pwp_globalGet; apply pwp_nil
      exact ⟨Or.inl rfl, rfl, rfl, by simp [r2CtxKey, hg6nz, hff]⟩

/-- **0-Hypothesis `r2CtxFor_pwp` (`$r2_ctx_for`, func 121, 75B)** on BOTH `allKernelEnv` and `verifyKernelEnv`! -/
theorem r2CtxFor_pwp_discharged {envM : ModuleEnv} {env : VEnv} {Inv : KnotInv env}
    (H : WhnfAuxHelperEnv envM) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e : UInt32), A.exprValid e →
      ∃ spec body, envM FuncId.r2_ctx_for = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 1 ∧ spec.numResults = 1 ∧
        PWP envM body.instrs ⟨initLocals [e], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem = m ∧ st1.globals = g ∧ r = r2CtxForKey m g e) := by
  intro m g lctx A _ e heV
  refine ⟨spec_121, ⟨1, r2CtxForInstrs⟩, H.h121, by rw [spec121_raw]; exact decode_r2_ctx_for, rfl, rfl, ?_⟩
  unfold r2CtxForInstrs
  apply pwp_globalGet; apply pwp_i32Eqz; apply pwp_ifElse
  · intro hg6
    have hg6z : (g 6 == 0) = true := by cases hb : (g 6 == 0) <;> simp [hb, boolToU32] at hg6 ⊢
    apply pwp_i32Const; apply pwp_ret
    intro _ r hr; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
    exact ⟨rfl, rfl, by simp [r2CtxForKey, hg6z]⟩
  · intro hg6
    have hg6nz : (g 6 == 0) = false := by cases hb : (g 6 == 0) <;> simp [hb, boolToU32] at hg6 ⊢
    apply pwp_nil; apply pwp_localGet
    have hP129 : PWP envM [.i32Const 0x0680001C, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
        ⟨initLocals [e], g, m, []⟩ (FuncPost (fun s => s.stack = [m.read32 (exprAddr e + 28)] ∧ s.globals = g ∧ s.mem = m)) :=
      (r2_expr_field_triple envM A (off := 28) rfl (by decide) heV _ rfl).toPWP
    refine pwp_call H.h129 dec_129_we rfl (by simpa [initLocals] using hP129) ?_
    rintro stF ⟨hstkF, hgF, hmF⟩ rvF hrvF
    rw [hstkF] at hrvF; simp only [spec_129, takeResults, Option.some.injEq] at hrvF; subst hrvF; rw [hgF, hmF]
    apply pwp_i32Const; apply pwp_i32ShrU; apply pwp_localSet; apply pwp_localGet; apply pwp_ifElse
    · intro hmfNz
      have h1 : (1 : UInt32) &&& 31 = 1 := rfl
      have hmfT : ((m.read32 (exprAddr e + 28) >>> 1) != 0) = true := by simpa [setAt, h1] using hmfNz
      apply pwp_localGet; apply pwp_globalGet; apply pwp_i32LeU; apply pwp_ifElse
      · intro hle
        have hleU : m.read32 (exprAddr e + 28) >>> 1 ≤ g 6 :=
          of_decide_eq_true (by simp only [setAt, beq_self_eq_true, ↓reduceIte, h1] at hle; cases hb : decide (m.read32 (exprAddr e + 28) >>> 1 ≤ g 6) <;> simp [hb, boolToU32] at hle ⊢)
        apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Load; intro ea hea _; apply pwp_ret
        have heaEq : ea = (0x39C00000 : UInt32) + ((m.read32 (exprAddr e + 28) >>> 1) <<< 2) := by
          have h2 : (2 : UInt32) &&& 31 = 2 := rfl
          rw [effAddr_eq_we hea, UInt32.add_comm]; simp [setAt, h1, h2]
        subst heaEq
        intro _ r hr; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
        exact ⟨rfl, rfl, by simp [r2CtxForKey, hg6nz, hmfT, hleU]⟩
      · intro hgt
        have hgtU : ¬ (m.read32 (exprAddr e + 28) >>> 1 ≤ g 6) := fun h => by
          simp only [setAt, beq_self_eq_true, ↓reduceIte, h1, decide_eq_true h, boolToU32] at hgt; exact absurd hgt (by decide)
        apply pwp_nil; apply pwp_globalGet; apply pwp_ret
        intro _ r hr; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
        exact ⟨rfl, rfl, by simp [r2CtxForKey, hg6nz, hmfT, hgtU]⟩
    · intro hmfZ
      have h1 : (1 : UInt32) &&& 31 = 1 := rfl
      have hmfF : ((m.read32 (exprAddr e + 28) >>> 1) != 0) = false := by
        simp only [setAt, beq_self_eq_true, ↓reduceIte, h1] at hmfZ; cases hb : ((m.read32 (exprAddr e + 28) >>> 1) != 0) <;> simp [hb] at hmfZ ⊢
      apply pwp_nil; apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
      apply pwp_i32Load; intro ea20 hea20 _; apply pwp_i32Eqz; apply pwp_ifElse
      · intro h20z
        have hea20Eq : ea20 = exprAddr e + 20 := by
          have h5 : (5 : UInt32) &&& 31 = 5 := rfl
          rw [effAddr_eq_we hea20, UInt32.add_zero]; simp only [setAt, initLocals, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem?_cons_zero, Option.getD_some, h5]
          unfold exprAddr; rw [show (0x06800014 : UInt32) = (0x06800000 : UInt32) + 20 from rfl, UInt32.add_assoc, UInt32.add_comm 20, ← UInt32.add_assoc]
        subst hea20Eq
        have h20T : (m.read32 (exprAddr e + 20) == 0) = true := by cases hb : (m.read32 (exprAddr e + 20) == 0) <;> simp [hb, boolToU32] at h20z ⊢
        refine pwp_call H.h117 (by rw [spec117_raw]; exact decode_r2_ctx_get) rfl r2_ctx_get_pwp ?_
        rintro stG ⟨hmG, hgG, hstkG⟩ rvG hrvG
        rw [hstkG] at hrvG; simp only [spec_117, takeResults, Option.some.injEq] at hrvG; subst hrvG; rw [hmG, hgG]
        apply pwp_ret; intro _ r hr; simp [takeResults] at hr; subst hr
        exact ⟨rfl, rfl, by simp [r2CtxForKey, hg6nz, hmfF, h20T]⟩
      · intro h20nz
        have hea20Eq : ea20 = exprAddr e + 20 := by
          have h5 : (5 : UInt32) &&& 31 = 5 := rfl
          rw [effAddr_eq_we hea20, UInt32.add_zero]; simp only [setAt, initLocals, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem?_cons_zero, Option.getD_some, h5]
          unfold exprAddr; rw [show (0x06800014 : UInt32) = (0x06800000 : UInt32) + 20 from rfl, UInt32.add_assoc, UInt32.add_comm 20, ← UInt32.add_assoc]
        subst hea20Eq
        have h20F : (m.read32 (exprAddr e + 20) == 0) = false := by cases hb : (m.read32 (exprAddr e + 20) == 0) <;> simp [hb, boolToU32] at h20nz ⊢
        apply pwp_nil; apply pwp_i32Const; apply pwp_nil
        intro _ r hr; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
        exact ⟨rfl, rfl, by simp [r2CtxForKey, hg6nz, hmfF, h20F]⟩

-- =============================================================================
-- 2. Discharged `spaPush_pwp` (`$r2_spa_push`, func 149, 47B)
-- =============================================================================

/-- **Discharged `spaPush_pwp` (`$r2_spa_push`, func 149, 47B)** on BOTH `allKernelEnv` and `verifyKernelEnv`:
    discharges BOTH the normal push (`g 9 < 0x3AFFFFF0`, returning `1` with extended `SpaArgsLayout`)
    AND the overflow bailout (`g 9 ≥ 0x3AFFFFF0`, calling `$set_error` and returning `0`). -/
theorem spaPush_pwp_discharged {envM : ModuleEnv} {env : VEnv} {Inv : KnotInv env}
    (H : WhnfAuxHelperEnv envM)
    (hScratchMod : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
      m'.sizeBytes = m.sizeBytes →
      (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m'.read8 x = m.read8 x) →
      (∀ i : Nat, i ≠ 9 → i ≠ 10 → i ≠ 33 → i ≠ 34 → g' i = g i) →
      g' 10 = g 10 →
      (∀ x : UInt32, 0x3B000000 ≤ x.toNat → x.toNat < (g 10).toNat → m'.read8 x = m.read8 x) →
      ∃ A' : ArenaValid m' g' env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr)
    (hSpaLo : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → 0x3A000000 ≤ (g 9).toNat)
    (hSetErr : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (c a1 a2 : UInt32) {locs rest is Q},
      (∀ m' (A' : ArenaValid m' g env lctx), KnotFrame A A' → Inv A' → PWP envM is ⟨locs, g, m', rest⟩ Q) →
      PWP envM (.call FuncId.set_error :: is) ⟨locs, g, m, a2 :: a1 :: c :: rest⟩ Q) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (baseSp arg : UInt32) (args : List VExpr), A.exprValid arg → SpaArgsLayout A baseSp (g 9) args →
      ∃ spec body, envM FuncId.r2_spa_push = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 1 ∧ spec.numResults = 1 ∧
        PWP envM body.instrs ⟨initLocals [arg], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
              (r ≠ 0 → SpaArgsLayout A1 baseSp (st1.globals 9) (A.denoteExpr arg :: args))) := by
  intro m g lctx A hI baseSp arg args hargV hSpa
  refine ⟨spec_149, ⟨1, r2SpaPushInstrs⟩, H.h149, decode_r2_spa_push, rfl, rfl, ?_⟩
  unfold r2SpaPushInstrs
  apply pwp_globalGet; apply pwp_localSet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32GeU; apply pwp_ifElse
  · intro _
    apply pwp_i32Const; apply pwp_localGet; apply pwp_localGet
    refine hSetErr A hI _ _ _ fun m' A' hF' hI' => ?_
    apply pwp_i32Const; apply pwp_ret
    intro _ r hr; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
    exact ⟨A', hF', hI', fun h => absurd rfl h⟩
  · intro hlt
    have hlo : 0x3A000000 ≤ (g 9).toNat := hSpaLo A hI
    have hhi : (g 9).toNat < 0x3AFFFFF0 := by
      have hnot : ¬ (0x3AFFFFF0 ≤ (g 9).toNat) := fun h => by
        have hge : (0x3AFFFFF0 : UInt32) ≤ g 9 := UInt32.le_iff_toNat_le.mpr (by rw [show (0x3AFFFFF0 : UInt32).toNat = 0x3AFFFFF0 by decide]; exact h)
        simp [setAt, decide_eq_true hge, boolToU32] at hlt
      omega
    apply pwp_nil; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store
    intro ea hea _ m1 hm1
    have heaEq : ea = g 9 := (effAddr_eq_we hea).trans (by simp [setAt, UInt32.add_zero])
    subst heaEq
    apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_globalSet; apply pwp_i32Const; apply pwp_nil
    have hdisj : ∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m1.read8 x = m.read8 x := fun x hx =>
      ByteMem.read8_store32_disjoint hm1 (by omega) (by unfold WhnfScratchRegion at hx; omega)
    have hwsB : ∀ x : UInt32, 0x3B000000 ≤ x.toNat → x.toNat < (g 10).toNat → m1.read8 x = m.read8 x := fun x hx _ =>
      ByteMem.read8_store32_disjoint hm1 (by omega) (by omega)
    obtain ⟨A1, hF1, hI1, hEV1, hDE1⟩ := hScratchMod (g' := setAt g 9 (g 9 + 4)) A hI (ByteMem.store32_sizeBytes hm1)
      hdisj (fun i h9 _ _ _ => by dsimp only [setAt]; rw [beq_false_of_ne h9]; rfl) rfl hwsB
    intro _ r hr; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
    refine ⟨A1, hF1, hI1, fun _ => ?_⟩
    obtain ⟨hLe, hDiff, hLen, hSlots⟩ := hSpa
    have hAdd4 : (g 9 + 4).toNat = (g 9).toNat + 4 := by rw [UInt32.toNat_add, show (4 : UInt32).toNat = 4 from rfl]; omega
    simp only [setAt, beq_self_eq_true, ↓reduceIte]
    refine ⟨by omega, by simp [hAdd4]; omega, by simp only [List.length_cons]; omega, fun k v hk => ?_⟩
    have hkLe : k < (A.denoteExpr arg :: args).length := by
      cases hget : (A.denoteExpr arg :: args)[k]? with
      | none => rw [hget] at hk; cases hk
      | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
      have hSub4 : g 9 + (4 : UInt32) - ((UInt32.ofNat 1) <<< 2) = g 9 := by
        rw [show ((UInt32.ofNat 1) <<< 2) = (4 : UInt32) by decide]
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hAdd4, show (4 : UInt32).toNat = 4 from rfl]; omega)), hAdd4, show (4 : UInt32).toNat = 4 from rfl]; omega
      have hVal : m1.read32 (g 9) = arg := by
        have hL0 : initLocals [arg] 0 = arg := rfl
        have := ByteMem.read32_store32_same hm1 (by omega); simpa [setAt, hL0] using this
      rw [hSub4, hVal, hEV1, hDE1]; exact ⟨A.expr_valid_ne0 arg hargV, hargV, rfl⟩
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hk
      simp only [List.length_cons] at hkLe
      obtain ⟨hpNe, hpV, hpD⟩ := hSlots k' v hk
      have hOff : (g 9 + (4 : UInt32) - (UInt32.ofNat (k' + 2) <<< 2)) = g 9 - (UInt32.ofNat (k' + 1) <<< 2) := by
        apply UInt32.toNat_inj.mp
        have hsh1 : (UInt32.ofNat (k' + 1) <<< 2).toNat = (k' + 1) * 4 := by
          rw [UInt32.toNat_shiftLeft, show (2 : UInt32).toNat % 32 = 2 by decide, UInt32.toNat_ofNat', Nat.shiftLeft_eq]; omega
        have hsh2 : (UInt32.ofNat (k' + 2) <<< 2).toNat = (k' + 2) * 4 := by
          rw [UInt32.toNat_shiftLeft, show (2 : UInt32).toNat % 32 = 2 by decide, UInt32.toNat_ofNat', Nat.shiftLeft_eq]; omega
        have hle1 : (UInt32.ofNat (k' + 1) <<< 2) ≤ g 9 := UInt32.le_iff_toNat_le.mpr (by rw [hsh1]; omega)
        have hle2 : (UInt32.ofNat (k' + 2) <<< 2) ≤ g 9 + 4 := UInt32.le_iff_toNat_le.mpr (by rw [hsh2, hAdd4]; omega)
        rw [UInt32.toNat_sub_of_le _ _ hle2, UInt32.toNat_sub_of_le _ _ hle1, hAdd4, hsh1, hsh2]; omega
      have hReadEq : m1.read32 (g 9 - (UInt32.ofNat (k' + 1) <<< 2)) = m.read32 (g 9 - (UInt32.ofNat (k' + 1) <<< 2)) := by
        have hsh1 : (UInt32.ofNat (k' + 1) <<< 2).toNat = (k' + 1) * 4 := by
          rw [UInt32.toNat_shiftLeft, show (2 : UInt32).toNat % 32 = 2 by decide, UInt32.toNat_ofNat', Nat.shiftLeft_eq]; omega
        have hle1 : (UInt32.ofNat (k' + 1) <<< 2) ≤ g 9 := UInt32.le_iff_toNat_le.mpr (by rw [hsh1]; omega)
        have hSubNat : (g 9 - (UInt32.ofNat (k' + 1) <<< 2)).toNat = (g 9).toNat - (k' + 1) * 4 := by
          rw [UInt32.toNat_sub_of_le _ _ hle1, hsh1]
        have hGe4 : (k' + 1) * 4 ≤ (g 9).toNat := by omega
        exact ByteMem.read32_store32_disjoint hm1 (by omega) (by rw [hSubNat]; omega) (Or.inr (by rw [hSubNat]; omega))
      rw [hOff, hReadEq, hEV1, hDE1]; exact ⟨hpNe, hpV, hpD⟩

-- =============================================================================
-- 3. Discharged `rebuildApp_pwp` (`$r2_rebuild_app`, func 152, 37B)
-- =============================================================================

/-- **Discharged `rebuildApp_pwp` (`$r2_rebuild_app`, func 152, 37B)** on BOTH `allKernelEnv` and `verifyKernelEnv`:
    general loop over arbitrary `args : List VExpr`, popping from Work Stack A and calling `$expr_mk_app`. -/
theorem rebuildApp_pwp_discharged {envM : ModuleEnv} {env : VEnv} {Inv : KnotInv env}
    (H : WhnfAuxHelperEnv envM)
    (hScratchMod : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
      m'.sizeBytes = m.sizeBytes →
      (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m'.read8 x = m.read8 x) →
      (∀ i : Nat, i ≠ 9 → i ≠ 10 → i ≠ 33 → i ≠ 34 → g' i = g i) →
      g' 10 = g 10 →
      (∀ x : UInt32, 0x3B000000 ≤ x.toNat → x.toNat < (g 10).toNat → m'.read8 x = m.read8 x) →
      ∃ A' : ArenaValid m' g' env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr)
    (hMkApp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (fn arg baseSp : UInt32) (restArgs : List VExpr),
        A.exprValid fn → A.exprValid arg → SpaArgsLayout A baseSp (g 9) restArgs →
        ∀ {locs rest is Q},
          (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
            SpaArgsLayout A' baseSp (g' 9) restArgs → A'.exprValid r →
            A'.denoteExpr r = .app (A.denoteExpr fn) (A.denoteExpr arg) →
            PWP envM is ⟨locs, g', m', r :: rest⟩ Q) →
          PWP envM (.call FuncId.expr_mk_app :: is) ⟨locs, g, m, arg :: fn :: rest⟩ Q) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (cur baseSp : UInt32) (args : List VExpr), A.exprValid cur → SpaArgsLayout A baseSp (g 9) args →
      ∃ spec body, envM FuncId.r2_rebuild_app = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 2 ∧ spec.numResults = 1 ∧
        PWP envM body.instrs ⟨initLocals [cur, baseSp], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
              A1.exprValid r ∧ A1.denoteExpr r = VExpr.mkAppList (A.denoteExpr cur) args) := by
  intro m g lctx A hI cur baseSp args hcurV hSpa
  refine ⟨spec_152, ⟨0, r2RebuildAppInstrs⟩, H.h152, decode_r2_rebuild_app, rfl, rfl, ?_⟩
  unfold r2RebuildAppInstrs; apply pwp_block
  let LoopInv : StatePred := fun s =>
    ∃ (AL : ArenaValid s.mem s.globals env lctx) (rem : List VExpr),
      KnotFrame A AL ∧ Inv AL ∧ s.stack = [] ∧ s.locals 1 = baseSp ∧
      AL.exprValid (s.locals 0) ∧ SpaArgsLayout AL baseSp (s.globals 9) rem ∧
      VExpr.mkAppList (AL.denoteExpr (s.locals 0)) rem = VExpr.mkAppList (A.denoteExpr cur) args
  refine pwp_loop LoopInv ⟨A, args, KnotFrame.refl A, hI, rfl, rfl, hcurV, hSpa, rfl⟩ fun s hInv => ?_
  obtain ⟨AL, rem, hFL, hIL, hstkL, hl1L, h0VL, hSpaL, hEqL⟩ := hInv
  rcases s with ⟨lL, gL, mL, stkL⟩; dsimp only at hstkL hl1L h0VL hSpaL hEqL; subst hstkL
  apply pwp_globalGet; apply pwp_localGet; apply pwp_i32LeU; apply pwp_brIf
  · intro hle
    have hleU : gL 9 ≤ baseSp := of_decide_eq_true (by rw [hl1L] at hle; cases hb : decide (gL 9 ≤ baseSp) <;> simp [hb, boolToU32] at hle ⊢)
    have hNil : rem = [] := by
      have h1 := UInt32.le_iff_toNat_le.mp hleU; obtain ⟨h2, hdiff, _, _⟩ := hSpaL
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hNil; apply pwp_localGet; apply pwp_nil
    intro _ r hr; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
    exact ⟨AL, hFL, hIL, h0VL, hEqL⟩
  · intro hgt
    have hgtNat : baseSp.toNat < (gL 9).toNat := by
      have hnot : ¬ (gL 9 ≤ baseSp) := fun h => by rw [hl1L] at hgt; simp [decide_eq_true h, boolToU32] at hgt
      rw [UInt32.le_iff_toNat_le] at hnot; omega
    obtain ⟨hLeS, hDiffS, hLenS, hSlotsS⟩ := hSpaL
    cases rem with
    | nil => simp at hDiffS; omega
    | cons a tl =>
      have hSub4 : (gL 9 - 4).toNat = (gL 9).toNat - 4 := by
        rw [UInt32.toNat_sub_of_le (gL 9) 4 (UInt32.le_iff_toNat_le.mpr (by rw [show (4 : UInt32).toNat = 4 from rfl]; simp at hDiffS; omega)), show (4 : UInt32).toNat = 4 from rfl]
      obtain ⟨_, haV, haD⟩ := hSlotsS 0 a (by simp)
      have haAddr : gL 9 - (UInt32.ofNat 1 <<< 2) = gL 9 - 4 := by rw [show (UInt32.ofNat 1 <<< 2) = (4 : UInt32) by decide]
      rw [haAddr] at haV haD
      apply pwp_globalGet; apply pwp_i32Const; apply pwp_i32Sub; apply pwp_globalSet
      obtain ⟨A1, hF1, hI1, hEV1, hDE1⟩ := hScratchMod (g' := setAt gL 9 (gL 9 - 4)) AL hIL rfl (fun _ _ => rfl)
        (fun i h9 _ _ _ => by dsimp only [setAt]; rw [beq_false_of_ne h9]; rfl) rfl (fun _ _ _ => rfl)
      have hSpaTl : SpaArgsLayout A1 baseSp (setAt gL 9 (gL 9 - 4) 9) tl := by
        simp only [setAt, beq_self_eq_true, ↓reduceIte, List.length_cons] at hDiffS hLenS ⊢
        refine ⟨by omega, by omega, by omega, fun k v hk => ?_⟩
        obtain ⟨hpNe, hpV, hpD⟩ := hSlotsS (k + 1) v (by simpa using hk)
        have hOff : (gL 9 - (4 : UInt32)) - (UInt32.ofNat (k + 1) <<< 2) = gL 9 - (UInt32.ofNat (k + 2) <<< 2) := by
          apply UInt32.toNat_inj.mp
          have hkLt : k < tl.length := (List.getElem?_eq_some_iff.mp hk).1
          have hsh1 : (UInt32.ofNat (k + 1) <<< 2).toNat = (k + 1) * 4 := by
            rw [UInt32.toNat_shiftLeft, show (2 : UInt32).toNat % 32 = 2 by decide, UInt32.toNat_ofNat', Nat.shiftLeft_eq]; omega
          have hsh2 : (UInt32.ofNat (k + 2) <<< 2).toNat = (k + 2) * 4 := by
            rw [UInt32.toNat_shiftLeft, show (2 : UInt32).toNat % 32 = 2 by decide, UInt32.toNat_ofNat', Nat.shiftLeft_eq]; omega
          have hle1 : (UInt32.ofNat (k + 1) <<< 2) ≤ gL 9 - 4 := UInt32.le_iff_toNat_le.mpr (by rw [hsh1, hSub4]; omega)
          have hle2 : (UInt32.ofNat (k + 2) <<< 2) ≤ gL 9 := UInt32.le_iff_toNat_le.mpr (by rw [hsh2]; omega)
          rw [UInt32.toNat_sub_of_le _ _ hle1, UInt32.toNat_sub_of_le _ _ hle2, hSub4, hsh1, hsh2]; omega
        rw [hOff, hEV1, hDE1]; exact ⟨hpNe, hpV, hpD⟩
      apply pwp_localGet; apply pwp_globalGet; apply pwp_i32Load; intro ea hea _
      have heaEq : ea = gL 9 - 4 := (effAddr_eq_we hea).trans (by simp [setAt, UInt32.add_zero]); subst heaEq
      refine hMkApp A1 hI1 (lL 0) (mL.read32 (gL 9 - 4)) baseSp tl (by rw [hEV1]; exact h0VL) (by rw [hEV1]; exact haV) hSpaTl fun m2 g2 A2 r2 hF2 hI2 hSpa2 hr2V hr2D => ?_
      apply pwp_localSet; apply pwp_br
      refine ⟨A2, tl, KnotFrame.trans hFL (KnotFrame.trans hF1 hF2), hI2, rfl, by simp [setAt, hl1L], by simp [setAt, hr2V], hSpa2, ?_⟩
      simp only [setAt, beq_self_eq_true, ↓reduceIte, hr2D, hDE1, haD]; exact hEqL

end Proofs.VerifyProfile
