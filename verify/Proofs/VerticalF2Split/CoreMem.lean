import Proofs.VerticalF2Split.CoreDecode

namespace Proofs.VerticalF2

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps

-- =============================================================================
-- 2. `ArenaValid` Preservation Helpers (Work Stack B, `$bump_cache_epoch`, Env Extension)
-- =============================================================================

private theorem venv_find_cons_of_fresh {env : VEnv} {d d' : VDecl} {c : VName}
    (hfresh : VEnv.find? env d.name = none) (hf : VEnv.find? env c = some d') :
    VEnv.find? (d :: env) c = some d' := by
  unfold VEnv.find? at hfresh hf ⊢
  simp only [List.find?_cons]
  by_cases heq : (d.name == c) = true
  · have hname : d.name = c := eq_of_beq heq
    subst hname; rw [hf] at hfresh; cases hfresh
  · simp [heq, hf]

mutual
  theorem isDefEq_weaken_env {env : VEnv} {d : VDecl} (hfresh : VEnv.find? env d.name = none) :
      ∀ {lctx e1 e2}, Spec.IsDefEq env lctx e1 e2 → Spec.IsDefEq (d :: env) lctx e1 e2
    | _, _, _, .refl e => .refl e
    | _, _, _, .symm h => .symm (isDefEq_weaken_env hfresh h)
    | _, _, _, .trans h1 h2 => .trans (isDefEq_weaken_env hfresh h1) (isDefEq_weaken_env hfresh h2)
    | _, _, _, .sort hs => .sort hs
    | _, _, _, .const hc => .const hc
    | _, _, _, .beta n dom body arg bi => .beta n dom body arg bi
    | _, _, _, .zeta n ty val body => .zeta n ty val body
    | _, _, _, .delta hf hlen => .delta (venv_find_cons_of_fresh hfresh hf) hlen
    | _, _, _, .fvarDelta hf hv => .fvarDelta hf hv
    | _, _, _, .mdata e => .mdata e
    | _, _, _, .app h1 h2 => .app (isDefEq_weaken_env hfresh h1) (isDefEq_weaken_env hfresh h2)
    | _, _, _, .lam h1 hfr hb1 hb2 h2 => .lam (isDefEq_weaken_env hfresh h1) hfr hb1 hb2 (isDefEq_weaken_env hfresh h2)
    | _, _, _, .forallE h1 hfr hb1 hb2 h2 => .forallE (isDefEq_weaken_env hfresh h1) hfr hb1 hb2 (isDefEq_weaken_env hfresh h2)
    | _, _, _, .proofIrrel hp h1 h2 =>
      .proofIrrel (hasType_weaken_env hfresh hp) (hasType_weaken_env hfresh h1) (hasType_weaken_env hfresh h2)
    | _, _, _, .eta hf =>
      .eta (hasType_weaken_env hfresh hf)
    | _, _, _, .proj hind hctor hidx hlen hget =>
      .proj (venv_find_cons_of_fresh hfresh hind) (venv_find_cons_of_fresh hfresh hctor) hidx hlen hget
    | _, _, _, .quot hq hm hl =>
      .quot (venv_find_cons_of_fresh hfresh hq) (venv_find_cons_of_fresh hfresh hm)
        (venv_find_cons_of_fresh hfresh hl)
    | _, _, _, .iota hrec hctor hls hps hms hmin hidx hcp hfs hget hev =>
      .iota (venv_find_cons_of_fresh hfresh hrec) (venv_find_cons_of_fresh hfresh hctor)
        hls hps hms hmin hidx hcp hfs hget hev
    | _, _, _, .natLitZero hf hlp =>
      .natLitZero (venv_find_cons_of_fresh hfresh hf) hlp
    | _, _, _, .natLitSucc hf hlp hlt =>
      .natLitSucc (venv_find_cons_of_fresh hfresh hf) hlp hlt
    | _, _, _, .strLit hf hlp =>
      .strLit (venv_find_cons_of_fresh hfresh hf) hlp

  theorem hasType_weaken_env {env : VEnv} {d : VDecl} (hfresh : VEnv.find? env d.name = none) :
      ∀ {lctx e ty}, Spec.HasType env lctx e ty → Spec.HasType (d :: env) lctx e ty
    | _, _, _, .sort u => .sort u
    | _, _, _, .fvar hf => .fvar hf
    | _, _, _, .const hf hlen => .const (venv_find_cons_of_fresh hfresh hf) hlen
    | _, _, _, .forallE h1 hfr hd hb h2 => .forallE (hasType_weaken_env hfresh h1) hfr hd hb (hasType_weaken_env hfresh h2)
    | _, _, _, .lam h1 hfr hd hb hbt h2 => .lam (hasType_weaken_env hfresh h1) hfr hd hb hbt (hasType_weaken_env hfresh h2)
    | _, _, _, .app h1 h2 => .app (hasType_weaken_env hfresh h1) (hasType_weaken_env hfresh h2)
    | _, _, _, .letE h1 h2 hfr ht hv hb hbt h3 =>
      .letE (hasType_weaken_env hfresh h1) (hasType_weaken_env hfresh h2) hfr ht hv hb hbt (hasType_weaken_env hfresh h3)
    | _, _, _, .litNat hf hlp => .litNat (venv_find_cons_of_fresh hfresh hf) hlp
    | _, _, _, .litStr hf hlp => .litStr (venv_find_cons_of_fresh hfresh hf) hlp
    | _, _, _, .proj hind hctor hls hps hidx hinner hfty =>
      .proj (venv_find_cons_of_fresh hfresh hind) (venv_find_cons_of_fresh hfresh hctor)
        hls hps hidx (hasType_weaken_env hfresh hinner) hfty
    | _, _, _, .mdata h => .mdata (hasType_weaken_env hfresh h)
    | _, _, _, .conv h1 hde h2 => .conv (hasType_weaken_env hfresh h1) (isDefEq_weaken_env hfresh hde) (hasType_weaken_env hfresh h2)
end

/--
  `$bump_cache_epoch` (func 11) soundness on `verticalEnv` (ZERO unproven callees!):
  Increments globals 11 and 12 without touching memory or any other global.
-/
theorem eval_bump_cache_epoch {env : ModuleEnv} {f : Nat} {locals globals : Nat → UInt32}
    {mem : ByteMem} {stack : List UInt32} {c : Control} {st' : ByteState}
    (h : byteEvalInstrs env f bumpCacheEpochInstrs ⟨locals, globals, mem, stack⟩ = .ok c st') :
    c = .normal ∧
    st'.globals = setAt (setAt globals 11 (globals 11 + 1)) 12 (globals 12 + 1) ∧
    st'.mem = mem ∧ st'.stack = stack := by
  unfold bumpCacheEpochInstrs at h
  obtain ⟨_, _, h⟩ := step_globalGet h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_i32Add h
  obtain ⟨_, _, h⟩ := step_globalSet h
  obtain ⟨_, _, h⟩ := step_globalGet h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_i32Add h
  obtain ⟨_, _, h⟩ := step_globalSet h
  obtain ⟨rfl, rfl⟩ := step_nil h
  have h12 : setAt globals 11 (globals 11 + 1) 12 = globals 12 := by simp [setAt]
  rw [h12]
  exact ⟨rfl, rfl, rfl, rfl⟩

/--
  `ArenaValid` preservation under Work Stack B writes (`[0x3B000000, 0x3C000000)`)
  and `g 10` (`$g_sp_b`) updates: none of `ArenaValid`'s invariants read Work Stack B or `g 10`.
-/
def ArenaValid.preserveWorkStackB {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    (hsize : m'.sizeBytes = m.sizeBytes)
    (hlo : memAgreeOn m m' 0x2C 0x3B000000)
    (hlp : memAgreeOn m m' 0x62000000 0x62800000)
    (hg2 : g' 2 = g 2) (hg5 : g' 5 = g 5) (hg6 : g' 6 = g 6) (hg7 : g' 7 = g 7)
    (hg11 : g' 11 = g 11) (hg12 : g' 12 = g 12) (hg14 : g' 14 = g 14)
    (hg18 : g' 18 = g 18) (hg40 : g' 40 = g 40) (hg41 : g' 41 = g 41) :
    ArenaValid m' g' env lctx := by
  have hlo1 : memAgreeOn m m' 0x2C 0x35000000 := fun a h1 h2 => hlo a h1 (by omega)
  have hlo2 : memAgreeOn m m' 0x2C 0x36000000 := fun a h1 h2 => hlo a h1 (by omega)
  have hhi1 : memAgreeOn m m' 0x37400000 0x3B000000 := fun a h1 h2 => hlo a (by omega) h2
  have hlvlRead : ∀ l off : UInt32, l.toNat < Kernel.levelMaxEntries → off.toNat ≤ 12 →
      m'.read32 (levelAddr l + off) = m.read32 (levelAddr l + off) := by
    intro l off hl hoff
    have ha := levelAddr_toNat l hl
    have hsum : (levelAddr l + off).toNat = 0x05000000 + l.toNat * 16 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold Kernel.levelMaxEntries at hl; omega
    exact (read32_eq_of_memAgreeOn hlo2 (by omega) (by unfold Kernel.levelMaxEntries at hl; omega)
      (by unfold Kernel.levelMaxEntries at hl; omega)).symm
  have hexprRead : ∀ e off : UInt32, e.toNat < exprMaxEntries → off.toNat ≤ 28 →
      m'.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := by
    intro e off he hoff
    have ha := exprAddr_toNat e he
    have hsum : (exprAddr e + off).toNat = 0x06800000 + e.toNat * 32 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold exprMaxEntries at he; omega
    exact (read32_eq_of_memAgreeOn hlo2 (by omega) (by unfold exprMaxEntries at he; omega)
      (by unfold exprMaxEntries at he; omega)).symm
  have hdeclRead : ∀ d off : UInt32, d.toNat < declMaxEntries → off.toNat ≤ 28 →
      m'.read32 (declAddr d + off) = m.read32 (declAddr d + off) := by
    intro d off hd hoff
    have ha := declAddr_toNat d hd
    have hsum : (declAddr d + off).toNat = 0x32800000 + d.toNat * 64 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold declMaxEntries at hd; omega
    exact (read32_eq_of_memAgreeOn hlo2 (by omega) (by unfold declMaxEntries at hd; omega)
      (by unfold declMaxEntries at hd; omega)).symm
  have henvHtRead : ∀ slot : UInt32, slot.toNat ≤ 0x1FFFFF →
      m'.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) := by
    intro slot hs
    have ha := envHtAddr_toNat slot hs
    exact (read32_eq_of_memAgreeOn hlo2 (by omega) (by omega) (by omega)).symm
  have hlvlHtRead : ∀ slot : UInt32, slot.toNat ≤ 0x1FFFFF →
      m'.read32 (lvlHtAddr slot) = m.read32 (lvlHtAddr slot) := by
    intro slot hs
    have ha := lvlHtAddr_toNat slot hs
    exact (read32_eq_of_memAgreeOn hlo2 (by omega) (by omega) (by omega)).symm
  have hnameHashEq : ∀ name : UInt32, name.toNat < 2097151 → chkNameHash m' name = chkNameHash m name := by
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
    have hr : m'.read32 ((0x0200000C : UInt32) + (name <<< 4)) = m.read32 ((0x0200000C : UInt32) + (name <<< 4)) :=
      (read32_eq_of_memAgreeOn hlo2 (by omega) (by omega) (by omega)).symm
    rw [hr]
  have hctxEq : ∀ e : UInt32, e.toNat < exprMaxEntries → r2CtxForKey m' g' e = r2CtxForKey m g e := by
    intro e he
    have hea := exprAddr_toNat e he
    have h28 : m'.read32 (exprAddr e + 28) = m.read32 (exprAddr e + 28) := hexprRead e 28 he (by decide)
    have h20 : m'.read32 (exprAddr e + 20) = m.read32 (exprAddr e + 20) := hexprRead e 20 he (by decide)
    have hr2c : m'.read32 0x2C = m.read32 0x2C := (read32_eq_of_memAgreeOn hlo1 (by decide) (by decide) (by decide)).symm
    have hr30 : m'.read32 0x30 = m.read32 0x30 := (read32_eq_of_memAgreeOn hlo1 (by decide) (by decide) (by decide)).symm
    have hr34 : m'.read32 0x34 = m.read32 0x34 := (read32_eq_of_memAgreeOn hlo1 (by decide) (by decide) (by decide)).symm
    unfold r2CtxForKey r2CtxKey
    rw [hg6, hg7, hg11, h28, h20, hr2c, hr30, hr34]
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
          exact (read32_eq_of_memAgreeOn hhi1 (by omega) (by unfold Kernel.lctxMaxEntries at hmfLe; omega)
            (by unfold Kernel.lctxMaxEntries at hmfLe; omega)).symm
        · simp [hle]
      · simp [hmf]
  exact {
    mem_size := by rw [hsize]; exact A.mem_size
    lvlValid := A.lvlValid
    denoteLevel := A.denoteLevel
    lvl_cnt_bound := by rw [hg2]; exact A.lvl_cnt_bound
    lvl_zero_valid := A.lvl_zero_valid
    lvl_zero_eq := A.lvl_zero_eq
    lvl_valid_lt := fun l hl => by rw [hg2]; exact A.lvl_valid_lt l hl
    lvl_node_spec := fun l hl => by
      have hlt : l.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
      have h0 : m'.read32 (levelAddr l) = m.read32 (levelAddr l) := by simpa using hlvlRead l 0 hlt (by decide)
      have h4 := hlvlRead l 4 hlt (by decide)
      have h8 := hlvlRead l 8 hlt (by decide)
      simpa only [h0, h4, h8] using A.lvl_node_spec l hl
    lvl_has_param := fun l hl => by
      have hlt : l.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
      have ha : ((0x37400000 : UInt32) + l).toNat = 0x37400000 + l.toNat := by
        rw [UInt32.toNat_add]; have hb : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
        rw [hb]; unfold Kernel.levelMaxEntries at hlt; omega
      have hr : m'.read8 ((0x37400000 : UInt32) + l) = m.read8 ((0x37400000 : UInt32) + l) :=
        (hhi1 _ (by omega) (by unfold Kernel.levelMaxEntries at hlt; omega)).symm
      rw [hr]; exact A.lvl_has_param l hl
    lvl_ht_mask_le := by rw [hg18]; exact A.lvl_ht_mask_le
    lvl_ht_sound := fun slot hs => by
      rw [hg18] at hs
      rw [hlvlHtRead slot (Nat.le_trans hs A.lvl_ht_mask_le)]
      exact A.lvl_ht_sound slot hs
    exprValid := A.exprValid
    denoteExpr := A.denoteExpr
    expr_valid_ne0 := A.expr_valid_ne0
    expr_valid_lt := A.expr_valid_lt
    expr_lbr_sound := fun e he => by
      rw [hexprRead e 24 (A.expr_valid_lt e he) (by decide)]; exact A.expr_lbr_sound e he
    expr_fvar_sound := fun e he => by
      rw [hexprRead e 28 (A.expr_valid_lt e he) (by decide)]; exact A.expr_fvar_sound e he
    expr_lp_sound := fun e he => by
      have hlt := A.expr_valid_lt e he
      have hsh : (e >>> 3).toNat = e.toNat / 8 := by
        rw [UInt32.toNat_shiftRight]; have h3 : (3 : UInt32).toNat % 32 = 3 := by decide
        rw [h3, Nat.shiftRight_eq_div_pow]
      have ha : ((0x62000000 : UInt32) + (e >>> 3)).toNat = 0x62000000 + e.toNat / 8 := by
        rw [UInt32.toNat_add, hsh]; have hb : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
        rw [hb]; unfold exprMaxEntries at hlt; omega
      have hr : m'.read8 ((0x62000000 : UInt32) + (e >>> 3)) = m.read8 ((0x62000000 : UInt32) + (e >>> 3)) :=
        (hlp _ (by omega) (by unfold exprMaxEntries at hlt; omega)).symm
      have heq : exprHasLpBit m' e = exprHasLpBit m e := by unfold exprHasLpBit; rw [hr]
      rw [heq]; exact A.expr_lp_sound e he
    expr_node_spec := fun e he => by
      have hlt := A.expr_valid_lt e he
      have h0 : m'.read32 (exprAddr e) = m.read32 (exprAddr e) := by simpa using hexprRead e 0 hlt (by decide)
      have h4 := hexprRead e 4 hlt (by decide)
      have h8 := hexprRead e 8 hlt (by decide)
      have h12 := hexprRead e 12 hlt (by decide)
      have h16 := hexprRead e 16 hlt (by decide)
      have hspec := A.expr_node_spec e he
      cases hd : A.denoteExpr e <;> simp only [hd] at hspec ⊢
      all_goals try (simpa only [h0, h4, h8, h12, h16] using hspec)
      · rcases hspec with ⟨ht, ha, hlen, hnil | ⟨hloB, hhiB, hmap⟩⟩
        · exact ⟨by rw [h0]; exact ht, by rw [h4]; exact ha, by rw [h12]; exact hlen, Or.inl (by rw [h12]; exact hnil)⟩
        · have hlist := readU32ListFrom_eq_of_memAgreeOn hlo2 0 (m.read32 (exprAddr e + 12)).toNat hloB hhiB (by decide)
          exact ⟨by rw [h0]; exact ht, by rw [h4]; exact ha, by rw [h12]; exact hlen,
                 Or.inr ⟨by rw [h8]; exact hloB, by rw [h8, h12]; exact hhiB,
                         by rw [h8, h12, ← hlist]; exact hmap⟩⟩
    sort_l1_sound := fun lvl hlvl hv => by
      have ha := sortL1Addr_toNat lvl hlvl
      have h0 : m'.read32 (sortL1Addr lvl) = m.read32 (sortL1Addr lvl) :=
        (read32_eq_of_memAgreeOn hlo2 (by omega) (by omega) (by omega)).symm
      have h4a : (sortL1Addr lvl + 4).toNat = 0x35201800 + lvl.toNat * 8 + 4 := by
        rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
      have h4 : m'.read32 (sortL1Addr lvl + 4) = m.read32 (sortL1Addr lvl + 4) :=
        (read32_eq_of_memAgreeOn hlo2 (by omega) (by omega) (by omega)).symm
      dsimp only
      rw [h0, h4, hg14]
      exact A.sort_l1_sound lvl hlvl hv
    lctx_sp_bound := by rw [hg6]; exact A.lctx_sp_bound
    lctx_sound := fun id hne hle => by
      rw [hg6] at hle
      have hid : id.toNat ≤ Kernel.lctxMaxEntries := Nat.le_trans (UInt32.le_iff_toNat_le.mp hle) A.lctx_sp_bound
      have ha := lctxAddr_toNat id hid
      have hr : m'.read32 (lctxAddr id) = m.read32 (lctxAddr id) :=
        (read32_eq_of_memAgreeOn hhi1 (by omega) (by unfold Kernel.lctxMaxEntries at hid; omega)
          (by unfold Kernel.lctxMaxEntries at hid; omega)).symm
      rw [hr]; exact A.lctx_sound id hne hle
    decl_cnt_bound := by rw [hg5]; exact A.decl_cnt_bound
    env_mask_bound := by rw [hg40]; exact A.env_mask_bound
    env_ht_sound := fun slot hs => by
      rw [hg40] at hs
      dsimp only
      rw [henvHtRead slot (Nat.le_trans hs A.env_mask_bound)]
      intro hne
      obtain ⟨hdlt, d, hfind, hdn, hdlp, hdlpL, hdtV, hdtD⟩ := A.env_ht_sound slot hs hne
      have h4 := hdeclRead _ 4 hdlt (by decide)
      have h8 := hdeclRead _ 8 hdlt (by decide)
      have h12 := hdeclRead _ 12 hdlt (by decide)
      have h16 := hdeclRead _ 16 hdlt (by decide)
      refine ⟨hdlt, d, by rw [h4]; exact hfind, by rw [h4]; exact hdn, by rw [h12]; exact hdlp, ?_,
              by rw [h16]; exact hdtV, by rw [h16]; exact hdtD⟩
      rcases hdlpL with h0 | ⟨hloD, hhiD, hlistD⟩
      · exact Or.inl h0
      · have hlist := readU32ListFrom_eq_of_memAgreeOn hlo2 0 d.lparams.length hloD hhiD (by decide)
        exact Or.inr ⟨by rw [h8]; exact hloD, by rw [h8]; exact hhiD, by rw [h8, ← hlist]; exact hlistD⟩
    env_ht_complete := fun name hname => by
      rw [hg5, hg40, hnameHashEq name hname]
      obtain ⟨h1, h2⟩ := A.env_ht_complete name hname
      refine ⟨h1, fun d hd => ?_⟩
      obtain ⟨k, hk, hne, hdn, hprev⟩ := h2 d hd
      have hstart : (chkNameHash m name &&& g 40).toNat ≤ (g 40).toNat := by
        rw [UInt32.toNat_and]; exact Nat.and_le_right
      have hslotLe : (probeSlot (chkNameHash m name &&& g 40) (g 40) k).toNat ≤ 0x1FFFFF :=
        Nat.le_trans (probeSlot_le _ _ hstart k) A.env_mask_bound
      have hdid := henvHtRead _ hslotLe
      have hdlt : (m.read32 (envHtAddr (probeSlot (chkNameHash m name &&& g 40) (g 40) k))).toNat < declMaxEntries :=
        (A.env_ht_sound _ (probeSlot_le _ _ hstart k) hne).1
      refine ⟨k, hk, by rw [hdid]; exact hne, ?_, fun j hj => ?_⟩
      · rw [hdid, hdeclRead _ 4 hdlt (by decide)]; exact hdn
      · have hjLe : (probeSlot (chkNameHash m name &&& g 40) (g 40) j).toNat ≤ 0x1FFFFF :=
          Nat.le_trans (probeSlot_le _ _ hstart j) A.env_mask_bound
        rw [henvHtRead _ hjLe]; exact hprev j hj
    infer_cache_sound := fun s hs => by
      have ha : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
        rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
        have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
        have hb : (0x36000000 : UInt32).toNat = 0x36000000 := by decide
        rw [h4, hb]; omega
      have hr0 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4)) = m.read32 ((0x36000000 : UInt32) + (s <<< 4)) :=
        (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
      have hr4 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + 4) = m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 4) := by
        have h4 : ((0x36000000 : UInt32) + (s <<< 4) + 4).toNat = 0x36000000 + s.toNat * 16 + 4 := by
          rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
        exact (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
      have hr8 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + 8) = m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 8) := by
        have h8 : ((0x36000000 : UInt32) + (s <<< 4) + 8).toNat = 0x36000000 + s.toNat * 16 + 8 := by
          rw [UInt32.toNat_add, ha]; have : (8 : UInt32).toNat = 8 := rfl; omega
        exact (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
      have hr12 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12) = m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12) := by
        have h12 : ((0x36000000 : UInt32) + (s <<< 4) + 12).toNat = 0x36000000 + s.toNat * 16 + 12 := by
          rw [UInt32.toNat_add, ha]; have : (12 : UInt32).toNat = 12 := rfl; omega
        exact (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
      dsimp only
      intro heV hep hlk hflag htyNe
      rw [hr0] at heV hlk
      have hepc : cacheEpochValid g' (m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) =
                  cacheEpochValid g (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) := by
        unfold cacheEpochValid; rw [hg11, hg12, hr12]
      rw [hepc] at hep
      rw [hr4, hctxEq _ (A.expr_valid_lt _ heV)] at hlk
      rw [hr8, hg41] at hflag
      rw [hr8] at htyNe
      rw [hr0, hr8]
      exact A.infer_cache_sound s hs heV hep hlk hflag htyNe
  }


end Proofs.VerticalF2
