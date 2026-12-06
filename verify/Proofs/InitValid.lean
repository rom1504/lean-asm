import Wasm.Eval
import Kernel
import Spec.TypeTheory
import Proofs.VerticalCore
import Proofs.MemorySafety

/-!
  `Proofs.InitValid` — Establishing `ArenaValid` from Wasm Initialization (`I0`).

  Proves that:
  1. The initial zeroed Wasm32 linear memory (`initMem`, 2,048 MiB) together with the
     module's declared initial globals (`initGlobals`) satisfies `ArenaValid initMem initGlobals [] []`
     for the empty environment `[]` (which satisfies `Spec.ValidEnv []`) and empty local context `[]`.
  2. After the `$kernel_init` initialization sequence on fresh memory (setting `Name.anonymous`,
     `Level.zero`, `g_initialized := 1`, and executing the real compiled Wasm32 `$write_canaries`
     bytecode), the resulting state `(postInitGlobals, m_final)` satisfies
     `ArenaValid m_final postInitGlobals [] []` AND real compiled Wasm32 `$check_canaries`
     returns `[1]`.
-/

namespace Proofs.InitValid

open Wasm Kernel Spec Proofs.VerticalCore Proofs.MemorySafety

-- =============================================================================
-- 1. Initial Zeroed Wasm32 Linear Memory & Module Globals (`wat/00_header.wat`)
-- =============================================================================

/-- Initial zeroed Wasm32 linear memory (32,768 pages = 2,048 MiB). -/
def initMem : ByteMem :=
  { sizeBytes := Kernel.memSizeBytes
  , read8     := fun _ => 0
  , writeLog  := [] }

/-- Initial Wasm32 module globals matching `wat/00_header.wat`..`wat/03_checker.wat`. -/
def initGlobals : Nat → UInt32
  | 0  => 0x00010000  -- g_str_ptr
  | 1  => 1           -- g_name_cnt (0 = Name.anonymous)
  | 2  => 1           -- g_level_cnt (0 = Level.zero)
  | 3  => 1           -- g_expr_cnt (0 = NULL)
  | 4  => 0x5C000000  -- g_aux_ptr
  | 5  => 1           -- g_decl_cnt (0 = NULL)
  | 6  => 0           -- g_lctx_sp
  | 7  => 1           -- g_lctx_gen
  | 8  => 1           -- g_lctx_reclaim_gen
  | 9  => 0x3A000000  -- g_sp_a
  | 10 => 0x3B000000  -- g_sp_b
  | 11 => 1           -- g_cache_epoch
  | 12 => 1           -- g_trans_epoch
  | 13 => 0x7FFFFFFF  -- g_decl_mark
  | 14 => 1           -- g_lsubst_epoch
  | 15 => 0           -- g_quot_init
  | 16 => 0           -- g_initialized
  | 17 => 0xFFFF      -- g_name_ht_mask
  | 18 => 0xFFFF      -- g_level_ht_mask
  | 19 => 0x3FFFF     -- g_expr_ht_mask
  | 20 => 0xFFFF      -- g_env_ht_mask
  | 40 => 0xFFFF      -- g_chk_env_mask
  | 41 => 0           -- g_chk_infer_only
  | _  => 0

theorem initMem_read32 (addr : UInt32) : initMem.read32 addr = 0 := by
  simp [initMem, ByteMem.read32]

-- =============================================================================
-- 2. General Builder: Any Zero-Table Memory with Initial Globals is `ArenaValid`
-- =============================================================================

/--
  Any `ByteMem` `m` of size `≥ Kernel.memSizeBytes` whose Level HT (`0x06000000..`),
  `level_has_param[0]` (`0x37400000`), Sort L1 cache[0] (`0x35201800`), and Env HT
  (`0x34800000..`) are zero satisfies `ArenaValid m g [] []` whenever `g` has the
  initial counter/mask/epoch values.
-/
def mkInitArenaValid {m : ByteMem} {g : Nat → UInt32}
    (hsize : Kernel.memSizeBytes ≤ m.sizeBytes)
    (hg2   : g 2 = 1)
    (hg5   : g 5 = 1)
    (hg6   : g 6 = 0)
    (hg14  : g 14 = 1)
    (hg18  : g 18 = 0xFFFF)
    (hg40  : g 40 = 0xFFFF)
    (hlp0  : m.read8 0x37400000 = 0)
    (hlht  : ∀ slot : UInt32, slot.toNat ≤ 0xFFFF → m.read32 (lvlHtAddr slot) = 0)
    (hsl1  : m.read32 (sortL1Addr 0) = 0)
    (heht  : ∀ slot : UInt32, slot.toNat ≤ 0xFFFF → m.read32 (envHtAddr slot) = 0) :
    ArenaValid m g [] [] where
  mem_size       := hsize
  lvlValid       := fun l => l = 0
  denoteLevel    := fun _ => .zero
  lvl_cnt_bound  := by rw [hg2]; decide
  lvl_zero_valid := rfl
  lvl_zero_eq    := rfl
  lvl_valid_lt   := fun l hl => by subst hl; rw [hg2]; decide
  lvl_node_spec  := fun l hl => hl
  lvl_has_param  := fun l hl => by
    subst hl
    have h0 : (0x37400000 : UInt32) + 0 = 0x37400000 := rfl
    rw [h0, hlp0]
    rfl
  lvl_ht_mask_le := by rw [hg18]; decide
  lvl_ht_sound   := fun slot hs => by
    dsimp only
    rw [hg18] at hs
    have hz := hlht slot hs
    intro hne
    exact absurd hz hne
  exprValid      := fun _ => False
  denoteExpr     := fun _ => .sort .zero
  expr_valid_ne0 := fun _ h => False.elim h
  expr_valid_lt  := fun _ h => False.elim h
  expr_lbr_sound := fun _ h => False.elim h
  expr_fvar_sound := fun _ h => False.elim h
  expr_lp_sound  := fun _ h => False.elim h
  expr_node_spec := fun _ h => False.elim h
  sort_l1_sound  := fun lvl _ hl => by
    dsimp only
    subst hl
    rw [hsl1, hg14]
    intro h
    cases h
  lctx_sp_bound  := by rw [hg6]; decide
  lctx_sound     := fun id hne hle => by
    rw [hg6] at hle
    have h0 : id.toBitVec.toNat = (0 : UInt32).toBitVec.toNat :=
      Nat.eq_zero_of_le_zero (UInt32.le_iff_toNat_le.mp hle)
    exact absurd (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)) hne
  decl_cnt_bound := by rw [hg5]; decide
  env_mask_bound := by rw [hg40]; decide
  env_ht_sound   := fun slot hs => by
    dsimp only
    rw [hg40] at hs
    have hz := heht slot hs
    intro hne
    exact absurd hz hne
  env_ht_complete := fun _ _ =>
    ⟨fun _ => rfl, fun _ h => by simp [VEnv.find?] at h⟩
  infer_cache_sound := fun _ _ h => False.elim h

-- =============================================================================
-- 3. Flagship Theorem (`initMem_arenaValid`): Fresh Zeroed Memory is `ArenaValid`
-- =============================================================================

/--
  **Flagship Theorem (`initMem_arenaValid`)**:
  The initial zeroed Wasm32 linear memory and initial module globals satisfy
  `ArenaValid initMem initGlobals [] []`, paired with `Spec.ValidEnv []`.
-/
def initMem_arenaValid : ArenaValid initMem initGlobals [] [] :=
  mkInitArenaValid
    (Nat.le_refl _)
    rfl rfl rfl rfl rfl rfl
    rfl
    (fun slot _ => initMem_read32 (lvlHtAddr slot))
    (initMem_read32 (sortL1Addr 0))
    (fun slot _ => initMem_read32 (envHtAddr slot))

theorem init_validEnv : Spec.ValidEnv [] := Spec.ValidEnv.nil

-- =============================================================================
-- 4. Post-`$kernel_init` State (Name.anon + Level.zero + `$write_canaries`)
-- =============================================================================

/-- Globals after `$kernel_init` runs on fresh memory (`g_initialized` set to `1`). -/
def postInitGlobals : Nat → UInt32 :=
  fun idx => if idx == 16 then 1 else initGlobals idx

private theorem writeCanariesMem_sizeBytes_eq (addrs : List UInt32) (mem : ByteMem) :
    (writeCanariesMem addrs mem).sizeBytes = mem.sizeBytes := by
  induction addrs generalizing mem with
  | nil => rfl
  | cons a rest ih => exact ih _

private theorem writeCanariesMem_read8_disjoint (addrs : List UInt32) (mem : ByteMem) (x : UInt32)
    (hdisj : ∀ c ∈ addrs, c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ x.toNat ∨ x.toNat < c.toNat)) :
    (writeCanariesMem addrs mem).read8 x = mem.read8 x := by
  induction addrs generalizing mem with
  | nil => rfl
  | cons c rest ih =>
    have hc := hdisj c List.mem_cons_self
    have hrest : ∀ c' ∈ rest, c'.toNat + 4 ≤ 2 ^ 32 ∧ (c'.toNat + 4 ≤ x.toNat ∨ x.toNat < c'.toNat) :=
      fun c' hc' => hdisj c' (List.mem_cons_of_mem c hc')
    rw [writeCanariesMem, List.foldl_cons]
    have hstep : (writeCanariesMem rest (Kernel.write32 mem c Kernel.canaryMagic)).read8 x =
        (Kernel.write32 mem c Kernel.canaryMagic).read8 x :=
      ih (Kernel.write32 mem c Kernel.canaryMagic) hrest
    change (writeCanariesMem rest (Kernel.write32 mem c Kernel.canaryMagic)).read8 x = mem.read8 x
    rw [hstep]
    unfold Kernel.write32
    have hne0 : (x == c) = false := beq_false_of_ne (fun h => by subst h; omega)
    have hne1 : (x == c + 1) = false := beq_false_of_ne (fun h => by
      have h1 : (c + 1).toNat = c.toNat + 1 := by
        rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
      have hx := congrArg UInt32.toNat h; omega)
    have hne2 : (x == c + 2) = false := beq_false_of_ne (fun h => by
      have h2 : (c + 2).toNat = c.toNat + 2 := by
        rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; omega
      have hx := congrArg UInt32.toNat h; omega)
    have hne3 : (x == c + 3) = false := beq_false_of_ne (fun h => by
      have h3 : (c + 3).toNat = c.toNat + 3 := by
        rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; omega
      have hx := congrArg UInt32.toNat h; omega)
    simp [hne0, hne1, hne2, hne3]

/--
  **Flagship Theorem (`postKernelInit_arenaValid`)**:
  Starting from `initMem`, writing `Name.anonymous` hash (`0x0200000C := 0x811C9DC5`),
  `Level.zero` hash (`0x0500000C := 0x9E3779B9`), and executing the real compiled
  Wasm32 `$write_canaries` bytecode yields a state `(postInitGlobals, m_final)` that:
  1. Satisfies `ArenaValid m_final postInitGlobals [] []`, AND
  2. Passes real compiled Wasm32 `$check_canaries` (returns `[1]`).
-/
theorem postKernelInit_arenaValid :
    ∃ m1 m2 m_final : ByteMem,
      initMem.store32 0x0200000C 0x811C9DC5 = some m1 ∧
      m1.store32 0x0500000C 0x9E3779B9 = some m2 ∧
      byteExecRaw kernelEnv 100 Generated.rawBody_write_canaries [] postInitGlobals m2 =
        some ([], postInitGlobals, m_final) ∧
      Nonempty (ArenaValid m_final postInitGlobals [] []) ∧
      byteExecRaw kernelEnv 130 Generated.rawBody_check_canaries [] postInitGlobals m_final =
        some ([1], postInitGlobals, m_final) := by
  -- Step 1: store Name.anonymous hash at 0x0200000C
  have hIB1 : initMem.inBounds32 0x0200000C = true := by
    simp [initMem, ByteMem.inBounds32, Kernel.memSizeBytes]
  obtain ⟨m1, hm1⟩ : ∃ m1, initMem.store32 0x0200000C 0x811C9DC5 = some m1 := by
    unfold ByteMem.store32; rw [hIB1]; exact ⟨_, rfl⟩
  have hm1sz : m1.sizeBytes = Kernel.memSizeBytes := by
    unfold ByteMem.store32 at hm1; rw [hIB1] at hm1; cases hm1; rfl
  -- Step 2: store Level.zero hash at 0x0500000C
  have hIB2 : m1.inBounds32 0x0500000C = true := by
    simp [ByteMem.inBounds32, hm1sz, Kernel.memSizeBytes]
  obtain ⟨m2, hm2⟩ : ∃ m2, m1.store32 0x0500000C 0x9E3779B9 = some m2 := by
    unfold ByteMem.store32; rw [hIB2]; exact ⟨_, rfl⟩
  have hm2sz : m2.sizeBytes = Kernel.memSizeBytes := by
    unfold ByteMem.store32 at hm2; rw [hIB2] at hm2; cases hm2; exact hm1sz
  -- Step 3: execute real compiled Wasm32 `$write_canaries`
  let m_final := writeCanariesMem Kernel.canaryAddrs m2
  obtain ⟨hwc, hcan⟩ := write_canaries_spec postInitGlobals m2 (by rw [hm2sz]; exact Nat.le_refl _)
  have hmfsz : m_final.sizeBytes = Kernel.memSizeBytes := by
    rw [writeCanariesMem_sizeBytes_eq, hm2sz]
  -- Step 4: `$check_canaries` returns [1]
  have hcc : byteExecRaw kernelEnv 130 Generated.rawBody_check_canaries [] postInitGlobals m_final =
      some ([1], postInitGlobals, m_final) := by
    have hraw := check_canaries_spec postInitGlobals m_final (by rw [hmfsz]; exact Nat.le_refl _)
    have hall : Kernel.canaryAddrs.all (fun a => m_final.read32 a == Kernel.canaryMagic) = true := by
      rw [List.all_eq_true]
      intro a ha
      rw [hcan a ha]
      exact beq_self_eq_true _
    simpa [hall] using hraw
  -- Helper: any byte disjoint from Name.anon hash, Level.zero hash, and all 19 canaries is 0
  have hzero8 : ∀ a : UInt32,
      (0x02000010 ≤ a.toNat ∨ a.toNat < 0x0200000C) →
      (0x05000010 ≤ a.toNat ∨ a.toNat < 0x0500000C) →
      (∀ c ∈ Kernel.canaryAddrs, c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ a.toNat ∨ a.toNat < c.toNat)) →
      m_final.read8 a = 0 := by
    intro a h1 h2 hc
    rw [writeCanariesMem_read8_disjoint Kernel.canaryAddrs m2 a hc]
    have ha2 := ByteMem.read8_store32_disjoint (a := a) hm2 (by decide) (by
      have h05 : (0x0500000C : UInt32).toNat = 0x0500000C := by decide
      omega)
    have ha1 := ByteMem.read8_store32_disjoint (a := a) hm1 (by decide) (by
      have h02 : (0x0200000C : UInt32).toNat = 0x0200000C := by decide
      omega)
    rw [ha2, ha1]; rfl
  have hzero32 : ∀ a : UInt32,
      a.toNat + 4 ≤ 2 ^ 32 →
      (0x02000010 ≤ a.toNat ∨ a.toNat + 4 ≤ 0x0200000C) →
      (0x05000010 ≤ a.toNat ∨ a.toNat + 4 ≤ 0x0500000C) →
      (∀ c ∈ Kernel.canaryAddrs, c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ a.toNat ∨ a.toNat + 4 ≤ c.toNat)) →
      m_final.read32 a = 0 := by
    intro a hnw h1 h2 hc
    have hbyte : ∀ k : Nat, k < 4 → m_final.read8 (a + UInt32.ofNat k) = 0 := by
      intro k hk
      have hak : (a + UInt32.ofNat k).toNat = a.toNat + k := by
        rw [UInt32.toNat_add, UInt32.toNat_ofNat']
        have hk32 : k % 2 ^ 32 = k := Nat.mod_eq_of_lt (by omega)
        rw [hk32]; exact Nat.mod_eq_of_lt (by omega)
      exact hzero8 (a + UInt32.ofNat k) (by omega) (by omega) (fun c hcm => by
        have ⟨hcnw, hcd⟩ := hc c hcm
        exact ⟨hcnw, by omega⟩)
    have hb0 : m_final.read8 a = 0 := by simpa using hbyte 0 (by omega)
    have hb1 : m_final.read8 (a + 1) = 0 := hbyte 1 (by omega)
    have hb2 : m_final.read8 (a + 2) = 0 := hbyte 2 (by omega)
    have hb3 : m_final.read8 (a + 3) = 0 := hbyte 3 (by omega)
    simp [ByteMem.read32, hb0, hb1, hb2, hb3]
  have hcanRange : ∀ lo hi : Nat,
      Kernel.canaryAddrs.all (fun c => decide (c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ lo ∨ hi ≤ c.toNat))) = true →
      ∀ c ∈ Kernel.canaryAddrs, c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ lo ∨ hi ≤ c.toNat) := by
    intro lo hi hall c hc
    rw [List.all_eq_true] at hall
    exact of_decide_eq_true (hall c hc)
  have hAV : ArenaValid m_final postInitGlobals [] [] :=
    mkInitArenaValid
      (by rw [hmfsz]; exact Nat.le_refl _)
      rfl rfl rfl rfl rfl rfl
      (hzero8 0x37400000 (by decide) (by decide) (fun c hcm => by
        have ⟨h1, h2⟩ := hcanRange 0x37400000 0x37400001 (by decide) c hcm
        have haddr : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
        exact ⟨h1, by omega⟩))
      (fun slot hs => by
        have ha := lvlHtAddr_toNat slot (by omega)
        exact hzero32 (lvlHtAddr slot) (by omega) (by omega) (by omega) (fun c hcm => by
          have ⟨h1, h2⟩ := hcanRange 0x06000000 0x06040000 (by decide) c hcm
          exact ⟨h1, by omega⟩))
      (by
        have ha := sortL1Addr_toNat 0 (by decide)
        have h0 : (0 : UInt32).toNat = 0 := rfl
        exact hzero32 (sortL1Addr 0) (by omega) (by omega) (by omega) (fun c hcm => by
          have ⟨h1, h2⟩ := hcanRange 0x35201800 0x35201804 (by decide) c hcm
          exact ⟨h1, by omega⟩))
      (fun slot hs => by
        have ha := envHtAddr_toNat slot (by omega)
        exact hzero32 (envHtAddr slot) (by omega) (by omega) (by omega) (fun c hcm => by
          have ⟨h1, h2⟩ := hcanRange 0x34800000 0x34840000 (by decide) c hcm
          exact ⟨h1, by omega⟩))
  exact ⟨m1, m2, m_final, hm1, hm2, hwc, ⟨hAV⟩, hcc⟩

end Proofs.InitValid
