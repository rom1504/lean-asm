import Proofs.InferAppBinder.InferBinder

/-!
  `Proofs.InferAppBinder.BinderLoops` — Reusable Loop & Frame-Preservation Proofs for
  `$chk_infer_binder` (func 240):
  - `exprField_pwp` (`$chk_expr_tag/a/b/c/d`, funcs 206..210)
  - `ArenaValid.of_workStackB_mod` (Work Stack B `[0x3B000000, 0x3C000000)` & `g 10` framing)
  - `BinderCalleeOps` (modular interface for arena/level/lctx-push constructors + recursive `infer_type`/`whnf`)
  - `chk_infer_binder_count_loop_pwp` (binder-counting loop)
  - `chk_infer_binder_up_forall_pwp` (`ForallE` up-loop with `level_mk_imax` + `HasType.forallE_spine_sound`)
  - `chk_infer_binder_up_lam_pwp` (`Lam` up-loop with `r2_abstract_range_triple` + `HasType.lam_spine_sound`)
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec Proofs.SubstAbstract

/-- Read-only helper: `$chk_expr_tag` (206), `$chk_expr_a` (207), `$chk_expr_b` (208),
    `$chk_expr_c` (209), `$chk_expr_d` (210) field accessors from `spec_206..210`. -/
theorem exprField_pwp {env : ModuleEnv} {m g envV lctx} (A : ArenaValid m g envV lctx)
    {e : UInt32} (heV : A.exprValid e) (off : UInt32) (hoff : off.toNat ≤ 28)
    {Q : CtrlPred}
    (hQ : Q .normal ⟨initLocals [e], g, m, [m.read32 (exprAddr e + off)]⟩) :
    PWP env [.i32Const ((0x06800000 : UInt32) + off), .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
      ⟨initLocals [e], g, m, []⟩ Q := by
  have heLt := A.expr_valid_lt e heV
  have hmem := A.mem_size
  have ⟨_, _, hA⟩ := shl5_off_eq hmem heLt off hoff
  apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
  apply pwp_i32Load
  intro addr heff _
  rw [Wasm.VCG.initLocals_zero] at heff
  have h0 : effectiveAddr (((0x06800000 : UInt32) + off) + (e <<< (5 &&& 31))) 0 =
      some (((0x06800000 : UInt32) + off) + (e <<< (5 &&& 31))) := by
    unfold effectiveAddr; simp; omega
  rw [h0] at heff; cases heff
  have hEq : ((0x06800000 : UInt32) + off) + (e <<< (5 &&& 31)) = exprAddr e + off := by
    rw [UInt32.add_comm]; exact hA
  rw [hEq]
  exact pwp_nil hQ

/-- Exact decodes of `$chk_expr_tag/a/b/c/d` (funcs 206..210) by `rfl`. -/
theorem decode_spec_206 : Decode.decodeBody spec_206.rawBytes = some ⟨0,
    [.i32Const ((0x06800000 : UInt32) + 0), .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
theorem decode_spec_207 : Decode.decodeBody spec_207.rawBytes = some ⟨0,
    [.i32Const ((0x06800000 : UInt32) + 4), .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
theorem decode_spec_208 : Decode.decodeBody spec_208.rawBytes = some ⟨0,
    [.i32Const ((0x06800000 : UInt32) + 8), .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
theorem decode_spec_209 : Decode.decodeBody spec_209.rawBytes = some ⟨0,
    [.i32Const ((0x06800000 : UInt32) + 12), .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
theorem decode_spec_210 : Decode.decodeBody spec_210.rawBytes = some ⟨0,
    [.i32Const ((0x06800000 : UInt32) + 16), .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

/-- `ArenaValid` is invariant under updates to `$g_sp_b` (`g 10`). -/
def ArenaValid.of_globals_eq_except_10 {m : ByteMem} {g g' : Nat → UInt32} {envV : VEnv} {lctx : VLctx}
    (A : ArenaValid m g envV lctx) (hg : ∀ k, k ≠ 10 → g' k = g k) :
    ArenaValid m g' envV lctx :=
  { mem_size := A.mem_size
    lvl_cnt_bound := by rw [hg 2 (by decide)]; exact A.lvl_cnt_bound
    lvlValid := A.lvlValid, denoteLevel := A.denoteLevel
    lvl_zero_valid := A.lvl_zero_valid, lvl_zero_eq := A.lvl_zero_eq
    lvl_valid_lt := fun l hl => by rw [hg 2 (by decide)]; exact A.lvl_valid_lt l hl
    lvl_node_spec := A.lvl_node_spec, lvl_has_param := A.lvl_has_param
    lvl_ht_mask_le := by rw [hg 18 (by decide)]; exact A.lvl_ht_mask_le
    lvl_ht_sound := fun s hs => by rw [hg 18 (by decide)] at hs; exact A.lvl_ht_sound s hs
    exprValid := A.exprValid, denoteExpr := A.denoteExpr
    expr_valid_ne0 := A.expr_valid_ne0, expr_valid_lt := A.expr_valid_lt
    expr_lbr_sound := A.expr_lbr_sound, expr_fvar_sound := A.expr_fvar_sound
    expr_lp_sound := A.expr_lp_sound, expr_node_spec := A.expr_node_spec
    sort_l1_sound := fun l hl hlv => by rw [hg 14 (by decide)]; exact A.sort_l1_sound l hl hlv
    lctx_sp_bound := by rw [hg 6 (by decide)]; exact A.lctx_sp_bound
    lctx_sound := fun id hne hle => by rw [hg 6 (by decide)] at hle; exact A.lctx_sound id hne hle
    decl_cnt_bound := by rw [hg 5 (by decide)]; exact A.decl_cnt_bound
    env_mask_bound := by rw [hg 40 (by decide)]; exact A.env_mask_bound
    env_ht_sound := fun s hs => by rw [hg 40 (by decide)] at hs; exact A.env_ht_sound s hs
    env_ht_complete := fun nm hnm => by
      rw [hg 5 (by decide), hg 40 (by decide)]; exact A.env_ht_complete nm hnm
    infer_cache_sound := fun s hs => by
      have h6 := hg 6 (by decide); have h7 := hg 7 (by decide)
      have h11 := hg 11 (by decide); have h12 := hg 12 (by decide); have h41 := hg 41 (by decide)
      simpa only [cacheEpochValid, r2CtxForKey, r2CtxKey, h6, h7, h11, h12, h41] using A.infer_cache_sound s hs }

private theorem probeSlot_le_mask' (start mask : UInt32) (k : Nat) (h0 : start.toNat ≤ mask.toNat) :
    (probeSlot start mask k).toNat ≤ mask.toNat := by
  cases k with
  | zero => exact h0
  | succ k' => simp only [probeSlot, UInt32.toNat_and]; exact Nat.and_le_right

/-- `ArenaValid` is invariant under writes to Work Stack B (`[0x3B000000, 0x3C000000)`). -/
def ArenaValid.of_workStackB_mem {m m' : ByteMem} {g : Nat → UInt32} {envV : VEnv} {lctx : VLctx}
    (A : ArenaValid m g envV lctx)
    (hsz : m'.sizeBytes = m.sizeBytes)
    (hmem : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → m'.read8 x = m.read8 x) :
    ArenaValid m' g envV lctx := by
  have hlo : memAgreeOn m m' 0x2C 0x36000000 := fun x _ h2 => (hmem x (Or.inl (by omega))).symm
  have hlp : memAgreeOn m m' 0x62000000 0x62800000 := fun x h1 _ => (hmem x (Or.inr (by omega))).symm
  have hbelow : memAgreeOn m m' 0x2C 0x3B000000 := fun x _ h2 => (hmem x (Or.inl h2)).symm
  have hlvlRead : ∀ l off : UInt32, l.toNat < Kernel.levelMaxEntries → off.toNat ≤ 12 →
      m'.read32 (levelAddr l + off) = m.read32 (levelAddr l + off) := by
    intro l off hl hoff
    have ha := levelAddr_toNat l hl
    have hsum : (levelAddr l + off).toNat = 0x05000000 + l.toNat * 16 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold Kernel.levelMaxEntries at hl; omega
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by unfold Kernel.levelMaxEntries at hl; omega)
      (by unfold Kernel.levelMaxEntries at hl; omega)).symm
  have hexprRead : ∀ e off : UInt32, e.toNat < exprMaxEntries → off.toNat ≤ 28 →
      m'.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := by
    intro e off he hoff
    have ha := exprAddr_toNat e he
    have hsum : (exprAddr e + off).toNat = 0x06800000 + e.toNat * 32 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold exprMaxEntries at he; omega
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by unfold exprMaxEntries at he; omega)
      (by unfold exprMaxEntries at he; omega)).symm
  have hdeclRead : ∀ d off : UInt32, d.toNat < declMaxEntries → off.toNat ≤ 28 →
      m'.read32 (declAddr d + off) = m.read32 (declAddr d + off) := by
    intro d off hd hoff
    have ha := declAddr_toNat d hd
    have hsum : (declAddr d + off).toNat = 0x32800000 + d.toNat * 64 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold declMaxEntries at hd; omega
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by unfold declMaxEntries at hd; omega)
      (by unfold declMaxEntries at hd; omega)).symm
  have henvHtRead : ∀ slot : UInt32, slot.toNat ≤ 0x1FFFFF →
      m'.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) := by
    intro slot hs; have ha := envHtAddr_toNat slot hs
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
  have hlvlHtRead : ∀ slot : UInt32, slot.toNat ≤ 0x1FFFFF →
      m'.read32 (lvlHtAddr slot) = m.read32 (lvlHtAddr slot) := by
    intro slot hs; have ha := lvlHtAddr_toNat slot hs
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
  exact
    { mem_size := by rw [hsz]; exact A.mem_size
      lvl_cnt_bound := A.lvl_cnt_bound
      lvlValid := A.lvlValid, denoteLevel := A.denoteLevel
      lvl_zero_valid := A.lvl_zero_valid, lvl_zero_eq := A.lvl_zero_eq
      lvl_valid_lt := A.lvl_valid_lt
      lvl_node_spec := fun l hl => by
        have hlt := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
        have h0 : m'.read32 (levelAddr l) = m.read32 (levelAddr l) := by simpa using hlvlRead l 0 hlt (by decide)
        simpa only [h0, hlvlRead l 4 hlt (by decide), hlvlRead l 8 hlt (by decide)] using A.lvl_node_spec l hl
      lvl_has_param := fun l hl => by
        have hlt := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
        have ha : ((0x37400000 : UInt32) + l).toNat = 0x37400000 + l.toNat := by
          rw [UInt32.toNat_add]; have : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
          unfold Kernel.levelMaxEntries at hlt; omega
        rw [hmem _ (Or.inl (by unfold Kernel.levelMaxEntries at hlt; omega))]
        exact A.lvl_has_param l hl
      lvl_ht_mask_le := A.lvl_ht_mask_le
      lvl_ht_sound := fun s hs => by
        simpa only [hlvlHtRead s (Nat.le_trans hs A.lvl_ht_mask_le)] using A.lvl_ht_sound s hs
      exprValid := A.exprValid, denoteExpr := A.denoteExpr
      expr_valid_ne0 := A.expr_valid_ne0, expr_valid_lt := A.expr_valid_lt
      expr_lbr_sound := fun e he => by
        rw [hexprRead e 24 (A.expr_valid_lt e he) (by decide)]; exact A.expr_lbr_sound e he
      expr_fvar_sound := fun e he => by
        rw [hexprRead e 28 (A.expr_valid_lt e he) (by decide)]; exact A.expr_fvar_sound e he
      expr_lp_sound := fun e he => by
        unfold exprHasLpBit
        have hlt := A.expr_valid_lt e he
        have hsh : (e >>> 3).toNat = e.toNat / 8 := by
          rw [UInt32.toNat_shiftRight]; have : (3 : UInt32).toNat % 32 = 3 := by decide
          rw [this]; simp [Nat.shiftRight_eq_div_pow]
        have ha : ((0x62000000 : UInt32) + (e >>> 3)).toNat = 0x62000000 + e.toNat / 8 := by
          rw [UInt32.toNat_add, hsh]; have : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
          unfold exprMaxEntries at hlt; omega
        rw [(hlp _ (by omega) (by unfold exprMaxEntries at hlt; omega)).symm]
        exact A.expr_lp_sound e he
      expr_node_spec := fun e he => by
        have hlt := A.expr_valid_lt e he
        have h0 : m'.read32 (exprAddr e) = m.read32 (exprAddr e) := by simpa using hexprRead e 0 hlt (by decide)
        have hspec := A.expr_node_spec e he
        cases hd : A.denoteExpr e <;>
          simp only [hd, h0, hexprRead e 4 hlt (by decide), hexprRead e 8 hlt (by decide),
            hexprRead e 12 hlt (by decide), hexprRead e 16 hlt (by decide)] at hspec ⊢
        case const n ls =>
          rcases hspec with ⟨ht, ha, hlen, h0c | ⟨hblo, hbhi, hmap⟩⟩
          · exact ⟨ht, ha, hlen, Or.inl h0c⟩
          · refine ⟨ht, ha, hlen, Or.inr ⟨hblo, hbhi, ?_⟩⟩
            rw [← readU32ListFrom_eq_of_memAgreeOn hlo 0 _ hblo hbhi (by decide)]; exact hmap
        all_goals exact hspec
      sort_l1_sound := fun lvl hl hlv => by
        have ha := sortL1Addr_toNat lvl hl
        have h0 : m'.read32 (sortL1Addr lvl) = m.read32 (sortL1Addr lvl) :=
          (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
        have h4 : m'.read32 (sortL1Addr lvl + 4) = m.read32 (sortL1Addr lvl + 4) := by
          have hsum : (sortL1Addr lvl + 4).toNat = 0x35201800 + lvl.toNat * 8 + 4 := by
            rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
          exact (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
        simpa only [h0, h4] using A.sort_l1_sound lvl hl hlv
      lctx_sp_bound := A.lctx_sp_bound
      lctx_sound := fun id hne hle => by
        have hid : id.toNat ≤ Kernel.lctxMaxEntries := Nat.le_trans hle A.lctx_sp_bound
        have ha := lctxAddr_toNat id hid
        have hr : m'.read32 (lctxAddr id) = m.read32 (lctxAddr id) :=
          (read32_eq_of_memAgreeOn hbelow (by omega) (by unfold Kernel.lctxMaxEntries at hid; omega)
            (by unfold Kernel.lctxMaxEntries at hid; omega)).symm
        simpa only [hr] using A.lctx_sound id hne hle
      decl_cnt_bound := A.decl_cnt_bound, env_mask_bound := A.env_mask_bound
      env_ht_sound := fun slot hs => by
        have hr := henvHtRead slot (Nat.le_trans hs A.env_mask_bound)
        dsimp only; intro hne; rw [hr] at hne ⊢
        obtain ⟨hdlt, d, hfind, hname, hlen, hlp', htv, htd⟩ := A.env_ht_sound slot hs hne
        refine ⟨hdlt, d, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [hdeclRead _ 4 hdlt (by decide)] using hfind
        · simpa only [hdeclRead _ 4 hdlt (by decide)] using hname
        · simpa only [hdeclRead _ 12 hdlt (by decide)] using hlen
        · rcases hlp' with h0 | ⟨hlo', hhi', hlEq⟩
          · exact Or.inl h0
          · refine Or.inr ⟨?_, ?_, ?_⟩
            · simpa only [hdeclRead _ 8 hdlt (by decide)] using hlo'
            · simpa only [hdeclRead _ 8 hdlt (by decide), hdeclRead _ 12 hdlt (by decide)] using hhi'
            · rw [hdeclRead _ 8 hdlt (by decide), ← readU32ListFrom_eq_of_memAgreeOn hlo 0 _ hlo' hhi' (by decide)]
              exact hlEq
        · simpa only [hdeclRead _ 16 hdlt (by decide)] using htv
        · simpa only [hdeclRead _ 16 hdlt (by decide)] using htd
      env_ht_complete := fun name hname => by
        have hnh : chkNameHash m' name = chkNameHash m name := by
          unfold chkNameHash
          have hsh : (name <<< 4).toNat = name.toNat * 16 := by
            rw [UInt32.toNat_shiftLeft]; have : (4 : UInt32).toNat % 32 = 4 := by decide
            rw [this, Nat.shiftLeft_eq]; omega
          have ha : ((33554444 : UInt32) + (name <<< 4)).toNat = 33554444 + name.toNat * 16 := by
            rw [UInt32.toNat_add, hsh]
            have hb : (33554444 : UInt32).toNat = 33554444 := by decide
            rw [hb]; omega
          have hr : m'.read32 ((33554444 : UInt32) + (name <<< 4)) = m.read32 ((33554444 : UInt32) + (name <<< 4)) :=
            (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
          rw [hr]
        obtain ⟨hEmpty, hFound⟩ := A.env_ht_complete name hname
        refine ⟨hEmpty, fun d hd => ?_⟩
        obtain ⟨k, hk, hne, hnm, hprev⟩ := hFound d hd
        have hstart : (chkNameHash m name &&& g 40).toNat ≤ (g 40).toNat := by
          rw [UInt32.toNat_and]; exact Nat.and_le_right
        refine ⟨k, hk, ?_, ?_, ?_⟩
        · rw [hnh, henvHtRead _ (Nat.le_trans (probeSlot_le_mask' _ _ _ hstart) A.env_mask_bound)]; exact hne
        · rw [hnh, henvHtRead _ (Nat.le_trans (probeSlot_le_mask' _ _ _ hstart) A.env_mask_bound)]
          have hdlt := (A.env_ht_sound _ (probeSlot_le_mask' _ _ _ hstart) hne).1
          rw [hdeclRead _ 4 hdlt (by decide)]; exact hnm
        · intro j hj
          rw [hnh, henvHtRead _ (Nat.le_trans (probeSlot_le_mask' _ _ _ hstart) A.env_mask_bound)]; exact hprev j hj
      infer_cache_sound := fun s hs => by
        have hca : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
          have hsh : (s <<< 4).toNat = s.toNat * 16 := by
            rw [UInt32.toNat_shiftLeft]; have : (4 : UInt32).toNat % 32 = 4 := by decide
            rw [this, Nat.shiftLeft_eq]; omega
          rw [UInt32.toNat_add, hsh]; have hb : (0x36000000 : UInt32).toNat = 0x36000000 := by decide
          rw [hb]; omega
        have hrc : ∀ off : UInt32, off.toNat ≤ 12 →
            m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) =
            m.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) := by
          intro off hoff
          have hsum : ((0x36000000 : UInt32) + (s <<< 4) + off).toNat = 0x36000000 + s.toNat * 16 + off.toNat := by
            rw [UInt32.toNat_add, hca]; omega
          exact (read32_eq_of_memAgreeOn hbelow (by omega) (by omega) (by omega)).symm
        have hr0 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4)) = m.read32 ((0x36000000 : UInt32) + (s <<< 4)) := by
          simpa using hrc 0 (by decide)
        dsimp only; rw [hr0, hrc 4 (by decide), hrc 8 (by decide), hrc 12 (by decide)]
        intro heV hep hlk hval hty
        have hctx : r2CtxForKey m' g (m.read32 ((0x36000000 : UInt32) + (s <<< 4))) =
            r2CtxForKey m g (m.read32 ((0x36000000 : UInt32) + (s <<< 4))) := by
          have hr2c : m'.read32 0x2C = m.read32 0x2C :=
            (read32_eq_of_memAgreeOn hlo (by decide) (by decide) (by decide)).symm
          have hr30 : m'.read32 0x30 = m.read32 0x30 :=
            (read32_eq_of_memAgreeOn hlo (by decide) (by decide) (by decide)).symm
          have hr34 : m'.read32 0x34 = m.read32 0x34 :=
            (read32_eq_of_memAgreeOn hlo (by decide) (by decide) (by decide)).symm
          have hck : r2CtxKey m' g = r2CtxKey m g := by unfold r2CtxKey; rw [hr2c, hr30, hr34]
          unfold r2CtxForKey
          have heLt := A.expr_valid_lt _ heV
          rw [hexprRead _ 28 heLt (by decide), hexprRead _ 20 heLt (by decide), hck]
          dsimp only
          split
          · rfl
          · split
            · split
              · rename_i _ _ hle
                have hle' : (m.read32 (exprAddr (m.read32 ((0x36000000 : UInt32) + (s <<< 4))) + 28) >>> 1).toNat ≤
                    Kernel.lctxMaxEntries := Nat.le_trans hle A.lctx_sp_bound
                have hsh : (((m.read32 (exprAddr (m.read32 ((0x36000000 : UInt32) + (s <<< 4))) + 28) >>> 1) <<< 2)).toNat =
                    (m.read32 (exprAddr (m.read32 ((0x36000000 : UInt32) + (s <<< 4))) + 28) >>> 1).toNat * 4 := by
                  rw [UInt32.toNat_shiftLeft]; have : (2 : UInt32).toNat % 32 = 2 := by decide
                  rw [this, Nat.shiftLeft_eq]; unfold Kernel.lctxMaxEntries at hle'; omega
                have hga : ((0x39C00000 : UInt32) +
                    ((m.read32 (exprAddr (m.read32 ((0x36000000 : UInt32) + (s <<< 4))) + 28) >>> 1) <<< 2)).toNat =
                    0x39C00000 + (m.read32 (exprAddr (m.read32 ((0x36000000 : UInt32) + (s <<< 4))) + 28) >>> 1).toNat * 4 := by
                  rw [UInt32.toNat_add, hsh]; have hb : (0x39C00000 : UInt32).toNat = 0x39C00000 := by decide
                  rw [hb]; unfold Kernel.lctxMaxEntries at hle'; omega
                exact (read32_eq_of_memAgreeOn hbelow (by omega) (by unfold Kernel.lctxMaxEntries at hle'; omega)
                  (by unfold Kernel.lctxMaxEntries at hle'; omega)).symm
              · rfl
            · rfl
        rw [hctx] at hlk
        exact A.infer_cache_sound s hs heV hep hlk hval hty }

/-- `ArenaValid` is invariant under simultaneous updates to Work Stack B and `$g_sp_b` (`g 10`). -/
def ArenaValid.of_workStackB_mod {m m' : ByteMem} {g g' : Nat → UInt32} {envV : VEnv} {lctx : VLctx}
    (A : ArenaValid m g envV lctx)
    (hsz : m'.sizeBytes = m.sizeBytes)
    (hg : ∀ k, k ≠ 10 → g' k = g k)
    (hmem : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → m'.read8 x = m.read8 x) :
    ArenaValid m' g' envV lctx :=
  ArenaValid.of_workStackB_mem (ArenaValid.of_globals_eq_except_10 A hg) hsz hmem

/-- Pure helper: folding `VLevel.imax` from right with `level_is_equiv u (.succ .zero)` skip
    preserves `VLevel.isEquiv` against the canonical `List.foldr VLevel.imax v`. -/
theorem level_fold_imax_step {u vAcc vTarget l2 : VLevel}
    (hAcc : vAcc.isEquiv l2)
    (hNext : (u.isEquiv (.succ .zero) ∧ vTarget = l2) ∨ vTarget = VLevel.imax u l2) :
    (VLevel.imax u vAcc).isEquiv vTarget := by
  intro val
  have ha := hAcc val
  rcases hNext with ⟨h1, rfl⟩ | rfl
  · have h1v := h1 val
    simp only [VLevel.eval] at h1v ⊢
    rw [h1v, ha]
    by_cases hz : VLevel.eval val vTarget = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte, Nat.max_def]; split <;> omega
  · simp only [VLevel.eval, ha]

/-- **Count-Loop Bytecode Theorem (`$cnt_lp` in `$chk_infer_binder` 240)**:
    Directly verifies the real Wasm32 bytecode of the binder-counting loop over `ByteMem`. -/
theorem chk_infer_binder_count_loop_pwp
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {m g} (A : ArenaValid m g envV lctx)
    (hEnv206 : env FuncId.chk_expr_tag = some spec_206)
    (hEnv209 : env FuncId.chk_expr_c = some spec_209)
    (root isForall : UInt32) (loc : Nat → UInt32)
    (hl5 : loc 5 = root) (hl6 : loc 6 = 0)
    (hl8 : loc 8 = if isForall != 0 then 6 else 5)
    (hrootV : A.exprValid root)
    (hSz : sizeOf (A.denoteExpr root) < 2 ^ 32)
    {tail : List Instr} {Q : CtrlPred}
    (hCont : ∀ (loc' : Nat → UInt32) (bs : List (VName × VExpr × UInt32)),
      (∀ k, k ≠ 5 → k ≠ 6 → loc' k = loc k) →
      bs.length = (loc' 6).toNat →
      A.exprValid (loc' 5) →
      A.denoteExpr root =
        (if isForall != 0 then wrapForall bs (A.denoteExpr (loc' 5))
         else wrapLam bs (A.denoteExpr (loc' 5))) →
      PWP env tail ⟨loc', g, m, []⟩ Q) :
    PWP env
      (.block .empty
        [.loop .empty
          [.localGet 5, .call FuncId.chk_expr_tag, .localGet 8, .i32Ne, .brIf 1,
           .localGet 6, .i32Const 1, .i32Add, .localSet 6,
           .localGet 5, .call FuncId.chk_expr_c, .localSet 5,
           .br 0]] :: tail)
      ⟨loc, g, m, []⟩ Q := by
  let Inv : StatePred := fun s =>
    s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧
    (∀ k, k ≠ 5 → k ≠ 6 → s.locals k = loc k) ∧
    ∃ bs : List (VName × VExpr × UInt32),
      bs.length = (s.locals 6).toNat ∧
      bs.length + sizeOf (A.denoteExpr (s.locals 5)) ≤ sizeOf (A.denoteExpr root) ∧
      A.exprValid (s.locals 5) ∧
      A.denoteExpr root =
        (if isForall != 0 then wrapForall bs (A.denoteExpr (s.locals 5))
         else wrapLam bs (A.denoteExpr (s.locals 5)))
  apply pwp_block
  refine pwp_loop Inv ?_ ?_
  · refine ⟨rfl, rfl, rfl, fun _ _ _ => rfl, [], by simp [hl6],
      by dsimp only; rw [hl5]; simp, by dsimp only; rw [hl5]; exact hrootV, ?_⟩
    dsimp only; rw [hl5]; split <;> rfl
  · intro s ⟨hg, hm, hstk, hlocK, bs, hlen, hszInv, hcurV, hwrap⟩
    cases s with | mk sloc sglob smem sstk =>
    dsimp only at hg hm hstk hlocK hlen hszInv hcurV hwrap
    subst hg; subst hm; subst hstk
    have hl8' : sloc 8 = if isForall != 0 then 6 else 5 := by rw [hlocK 8 (by decide) (by decide), hl8]
    apply pwp_localGet
    refine pwp_call hEnv206 decode_spec_206 rfl ?_
    simp only [List.nil_append]
    refine exprField_pwp A hcurV 0 (by decide) ?_
    intro _ resT htrT
    obtain ⟨tag, rfl⟩ := takeResults_one_eq htrT
    change takeResults 1 [smem.read32 (exprAddr (sloc 5) + 0)] = some [tag] at htrT
    simp [takeResults] at htrT; subst htrT
    simp only [List.cons_append, List.nil_append]
    apply pwp_localGet; apply pwp_i32Ne
    apply pwp_brIf
    · intro _; exact hCont sloc bs hlocK hlen hcurV hwrap
    · intro hEqTag
      have hTagMatch : smem.read32 (exprAddr (sloc 5)) = (if isForall != 0 then 6 else 5) := by
        rw [hl8'] at hEqTag; by_cases hF : isForall = 0 <;> simp [hF, Wasm.boolToU32] at hEqTag ⊢ <;> exact hEqTag
      apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_localSet
      apply pwp_localGet
      refine pwp_call hEnv209 decode_spec_209 rfl ?_
      simp only [List.nil_append, Wasm.VCG.setAt_ne _ _ (show (5 : Nat) ≠ 6 by decide)]
      refine exprField_pwp A hcurV 12 (by decide) ?_
      intro _ resC htrC
      obtain ⟨cVal, rfl⟩ := takeResults_one_eq htrC
      change takeResults 1 [smem.read32 (exprAddr (sloc 5) + 12)] = some [cVal] at htrC
      simp [takeResults] at htrC; subst htrC
      simp only [List.cons_append, List.nil_append]
      apply pwp_localSet; apply pwp_br
      have hns := A.expr_node_spec (sloc 5) hcurV
      have hlocK' : ∀ k, k ≠ 5 → k ≠ 6 → setAt (setAt sloc 6 (sloc 6 + 1)) 5 (smem.read32 (exprAddr (sloc 5) + 12)) k = loc k := by
        intro k hk5 hk6; simp [setAt, hk5, hk6, hlocK k hk5 hk6]
      by_cases hF : (isForall != 0) = true
      · simp only [hF, ↓reduceIte] at hTagMatch hwrap
        cases hd : A.denoteExpr (sloc 5) <;> simp [hd] at hns <;>
          try (rw [hns.1] at hTagMatch; cases hTagMatch)
        rename_i nm dom bd bi
        obtain ⟨_, _, _, _, hbdV, hbdD, _⟩ := hns
        have hSzDrop : sizeOf bd + 1 ≤ sizeOf (VExpr.forallE nm dom bd bi) := by simp; omega
        rw [hd] at hszInv
        have hNoWrap : (sloc 6).toNat + 1 < 2 ^ 32 := by omega
        refine ⟨rfl, rfl, rfl, hlocK', bs ++ [(nm, dom, bi)], ?_, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_cons, List.length_nil, setAt,
            show (6 == 5) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
          rw [UInt32.toNat_add]; have h1 : (1 : UInt32).toNat = 1 := rfl
          rw [h1, Nat.mod_eq_of_lt hNoWrap, hlen]
        · simp only [List.length_append, List.length_cons, List.length_nil, setAt, beq_self_eq_true, ↓reduceIte, hbdD]
          omega
        · simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hbdV
        · simp only [hF, ↓reduceIte, setAt, beq_self_eq_true, hbdD]
          rw [hwrap, hd]; clear hwrap hd hlen hszInv
          induction bs with
          | nil => rfl
          | cons p ps ihp => rcases p with ⟨n1, d1, b1⟩; simp [wrapForall, ihp]
      · simp only [hF, Bool.false_eq_true, ↓reduceIte] at hTagMatch hwrap
        cases hd : A.denoteExpr (sloc 5) <;> simp [hd] at hns <;>
          try (rw [hns.1] at hTagMatch; cases hTagMatch)
        rename_i nm dom bd bi
        obtain ⟨_, _, _, _, hbdV, hbdD, _⟩ := hns
        have hSzDrop : sizeOf bd + 1 ≤ sizeOf (VExpr.lam nm dom bd bi) := by simp; omega
        rw [hd] at hszInv
        have hNoWrap : (sloc 6).toNat + 1 < 2 ^ 32 := by omega
        refine ⟨rfl, rfl, rfl, hlocK', bs ++ [(nm, dom, bi)], ?_, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_cons, List.length_nil, setAt,
            show (6 == 5) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
          rw [UInt32.toNat_add]; have h1 : (1 : UInt32).toNat = 1 := rfl
          rw [h1, Nat.mod_eq_of_lt hNoWrap, hlen]
        · simp only [List.length_append, List.length_cons, List.length_nil, setAt, beq_self_eq_true, ↓reduceIte, hbdD]
          omega
        · simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hbdV
        · simp only [hF, Bool.false_eq_true, ↓reduceIte, setAt, beq_self_eq_true, hbdD]
          rw [hwrap, hd]; clear hwrap hd hlen hszInv
          induction bs with
          | nil => rfl
          | cons p ps ihp => rcases p with ⟨n1, d1, b1⟩; simp [wrapLam, ihp]

end Proofs.InferAppBinder
