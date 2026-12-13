import Proofs.Completeness.WorkStackB
import Proofs.WhnfDefEqSound.WhnfCache
import Generated.Decoded.DefEqCache

/-!
  `Proofs.Completeness.DefEqComplete` — Real-Bytecode `$is_def_eq_types` (`spec_204`) and
  `$r2_is_def_eq_cached` (`spec_205`, 506 bytes) Completeness on `Generated.All.allKernelEnv`
  under `ArenaBudget` + `ArenaMono` + `CompleteState`.

  Covers:
  1. Shared `WhnfScratchRegion` preservation (`arenaBudget_of_whnf_scratch_mod` / `completeState_of_whnf_scratch_mod`).
  2. Pointer-identical fast path (`e1 = e2`, zero allocations, zero callee contracts).
  3. 2-way DefEq cache hit path (way 0, zero allocations, zero callee contracts).
  (Syntactic `Sort`/`Const`/`App`/`Lam`/`ForallE` structural equivalence in `$r2_is_def_eq_core`
   is in `Proofs.Completeness.DefEqStructComplete`.)
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.WhnfDefEqSound

-- 1. Shared Scratch-Region Preservation (`WhnfScratchRegion`: stats + DefEq cache + Work Stacks A/B)

theorem arenaBudget_of_whnf_scratch_mod {m m' : ByteMem} {g g' : Nat → UInt32} {l e d : Nat}
    (B : ArenaBudget m g l e d) (hsz : m'.sizeBytes = m.sizeBytes)
    (hmem : ∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m'.read8 x = m.read8 x)
    (hg : ∀ i : Nat, i ≠ 9 → i ≠ 10 → i ≠ 33 → i ≠ 34 → g' i = g i) :
    ArenaBudget m' g' l e d := by
  have ⟨hcore, _, _, _, _⟩ := memAgreeOn_of_scratch hmem
  have h60 : m'.read32 60 = m.read32 60 :=
    (read32_eq_of_memAgreeOn hcore (c := 60) (by decide) (by decide) (by decide)).symm
  exact {
    memSize := by rw [hsz]; exact B.memSize
    lvlCap := by rw [hg 2 (by decide) (by decide) (by decide) (by decide)]; exact B.lvlCap
    lvlNoRehash := by rw [hg 2 (by decide) (by decide) (by decide) (by decide), hg 18 (by decide) (by decide) (by decide) (by decide)]; exact B.lvlNoRehash
    lvlMaskLe := by rw [hg 18 (by decide) (by decide) (by decide) (by decide)]; exact B.lvlMaskLe
    exprCap := by rw [hg 3 (by decide) (by decide) (by decide) (by decide)]; exact B.exprCap
    exprNoRehash := by rw [hg 3 (by decide) (by decide) (by decide) (by decide), hg 19 (by decide) (by decide) (by decide) (by decide)]; exact B.exprNoRehash
    exprMaskLe := by rw [hg 19 (by decide) (by decide) (by decide) (by decide)]; exact B.exprMaskLe
    declCap := by rw [hg 5 (by decide) (by decide) (by decide) (by decide)]; exact B.declCap
    declNoGrow := by rw [hg 5 (by decide) (by decide) (by decide) (by decide), hg 40 (by decide) (by decide) (by decide) (by decide)]; exact B.declNoGrow
    envMaskLe := by rw [hg 40 (by decide) (by decide) (by decide) (by decide)]; exact B.envMaskLe
    persistent := by rw [hg 13 (by decide) (by decide) (by decide) (by decide)]; exact B.persistent
    lctxEmpty := by rw [hg 6 (by decide) (by decide) (by decide) (by decide)]; exact B.lctxEmpty
    clean60 := by rw [h60]; exact B.clean60
    g5Pos := by rw [hg 5 (by decide) (by decide) (by decide) (by decide)]; exact B.g5Pos
    gInit := by rw [hg 5 (by decide) (by decide) (by decide) (by decide), hg 40 (by decide) (by decide) (by decide) (by decide)]; exact B.gInit }

theorem completeState_of_whnf_scratch_mod {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    {l e d : Nat} (S : CompleteState m g env) (B : ArenaBudget m g l e d)
    (hsz : m'.sizeBytes = m.sizeBytes)
    (hmem : ∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m'.read8 x = m.read8 x)
    (hg : ∀ i : Nat, i ≠ 9 → i ≠ 10 → i ≠ 33 → i ≠ 34 → g' i = g i) :
    ArenaBudget m' g' l e d ∧ ∃ S' : CompleteState m' g' env, ArenaMono S.f3.arena S'.f3.arena := by
  have ⟨hcore, _, hinfer, _, _⟩ := memAgreeOn_of_scratch hmem
  have h60 : m'.read32 60 = m.read32 60 := (read32_eq_of_memAgreeOn hcore (c := 60) (by decide) (by decide) (by decide)).symm
  let A' : ArenaValid m' g' env [] := Proofs.WhnfDefEqSound.ArenaValid.of_whnf_scratch_mod S.f3.arena hsz hmem hg
  have hrExpr : ∀ e off : UInt32, S.f3.arena.exprValid e → off.toNat ≤ 28 → m'.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := by
    intro e off he hoff; have hlt := S.f3.arena.expr_valid_lt e he; have hea := exprAddr_toNat e hlt; have hmax : exprMaxEntries = 20971519 := rfl
    exact (read32_eq_of_memAgreeOn hcore (c := exprAddr e + off) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
  have hrEnv : ∀ sl : UInt32, sl.toNat ≤ (g 40).toNat → m'.read32 (envHtAddr sl) = m.read32 (envHtAddr sl) := by
    intro sl hsl; have hml := B.envMaskLe; have ha := envHtAddr_toNat sl (by omega)
    exact (read32_eq_of_memAgreeOn hcore (c := envHtAddr sl) (by omega) (by omega) (by omega)).symm
  have hrDecl : ∀ did off : UInt32, did.toNat < declMaxEntries → off.toNat ≤ 16 → m'.read32 (declAddr did + off) = m.read32 (declAddr did + off) := by
    intro did off hd hoff; have hda := declAddr_toNat did hd; have hdm : declMaxEntries = 524287 := rfl
    exact (read32_eq_of_memAgreeOn hcore (c := declAddr did + off) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
  have hg2 := hg 2 (by decide) (by decide) (by decide) (by decide); have hg3 := hg 3 (by decide) (by decide) (by decide) (by decide)
  have hg5 := hg 5 (by decide) (by decide) (by decide) (by decide); have hg11 := hg 11 (by decide) (by decide) (by decide) (by decide)
  have hg12 := hg 12 (by decide) (by decide) (by decide) (by decide); have hg14 := hg 14 (by decide) (by decide) (by decide) (by decide)
  have hg18 := hg 18 (by decide) (by decide) (by decide) (by decide); have hg40 := hg 40 (by decide) (by decide) (by decide) (by decide)
  let hF3' : F3KernelState m' g' env := {
    arena := A', validEnv := S.f3.validEnv, hgInit := by rw [hg5, hg40]; exact S.f3.hgInit, hclean60 := by rw [h60]; exact S.f3.hclean60
    hdidLtCnt := fun sl hsl => by rw [hg40] at hsl; rw [hg5, hrEnv sl hsl]; exact S.f3.hdidLtCnt sl hsl
    hAuxDisjExpr := fun e he n ls hde => by rw [hrExpr e 8 he (by decide), hrExpr e 12 he (by decide)]; exact S.f3.hAuxDisjExpr e he n ls hde
    hAuxDisjDecl := fun sl hsl => by
      dsimp only at hsl ⊢; rw [hg40] at hsl; rw [hrEnv sl hsl]; intro hne; have hlt := (S.f3.arena.env_ht_sound sl hsl hne).1
      rw [hrDecl _ 8 hlt (by decide), hrDecl _ 12 hlt (by decide)]; exact S.f3.hAuxDisjDecl sl hsl hne }
  let hS' : CompleteState m' g' env := {
    f3 := hF3', hidNe0 := by rw [hg3]; exact S.hidNe0, hidLt := by rw [hg3]; exact S.hidLt
    hfresh := fun e he => by rw [hg3]; exact S.hfresh e he, hg18Pow2 := by rw [hg18]; exact S.hg18Pow2, hg40Pow2 := by rw [hg40]; exact S.hg40Pow2
    hfmaxAll := fun e he => by unfold FmaxBitInv; rw [hrExpr e 28 he (by decide)]; exact S.hfmaxAll e he
    hlvlOcc := by
      rw [hg18, hg2]; have heq : lvlHtOccupied m' (g 18) = lvlHtOccupied m (g 18) := by
        unfold lvlHtOccupied; apply List.countP_congr; intro i hi; rw [List.mem_range] at hi
        have hml := B.lvlMaskLe; have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        have ha := lvlHtAddr_toNat (UInt32.ofNat i) (by omega)
        rw [(read32_eq_of_memAgreeOn hcore (c := lvlHtAddr (UInt32.ofNat i)) (by omega) (by omega) (by omega)).symm]
      rw [heq]; exact S.hlvlOcc
    henvOcc := by
      rw [hg40, hg5]; have heq : envHtOccupied m' (g 40) = envHtOccupied m (g 40) := by
        unfold envHtOccupied; apply List.countP_congr; intro i hi; rw [List.mem_range] at hi
        have hml := B.envMaskLe; have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        rw [hrEnv (UInt32.ofNat i) (by omega)]
      rw [heq]; exact S.henvOcc
    hSortL1Fresh := fun id hid1 hid2 => by
      rw [hg2] at hid1; rw [hg14]; have ha := sortL1Addr_toNat id hid2
      rw [(read32_eq_of_memAgreeOn hcore (c := sortL1Addr id) (by omega) (by omega) (by omega)).symm]; exact S.hSortL1Fresh id hid1 hid2
    hInferFresh := fun id hid s hs => by
      rw [hg3] at hid; dsimp only; have h12n : (12 : UInt32).toNat = 12 := rfl
      have hca : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
        rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]; have h4 : (4 : UInt32).toNat % 32 = 4 := (by decide)
        have h36 : (0x36000000 : UInt32).toNat = 0x36000000 := (by decide); rw [h4, h36, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
      have h0 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4)) = m.read32 ((0x36000000 : UInt32) + (s <<< 4)) :=
        (read32_eq_of_memAgreeOn hinfer (c := (0x36000000 : UInt32) + (s <<< 4)) (by omega) (by omega) (by omega)).symm
      have h12 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12) = m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12) :=
        (read32_eq_of_memAgreeOn hinfer (c := (0x36000000 : UInt32) + (s <<< 4) + 12)
          (by rw [UInt32.toNat_add, h12n, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, h12n, Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [UInt32.toNat_add, h12n, Nat.mod_eq_of_lt (by omega)]; omega)).symm
      have hep : cacheEpochValid g' (m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) = cacheEpochValid g (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) := by
        rw [h12]; unfold cacheEpochValid; rw [hg11, hg12]
      rw [hep, h0]; exact S.hInferFresh id hid s hs
    hConstLo := fun e he n ls hde => by
      dsimp only; rw [hrExpr e 8 he (by decide), hrExpr e 12 he (by decide), hg3, hg2]
      rcases S.hConstLo e he n ls hde with h0 | ⟨hlo, hhi, hltL⟩
      · exact Or.inl h0
      · refine Or.inr ⟨hlo, hhi, fun l hl => ?_⟩
        have he3 := exprAddr_toNat (g 3) S.hidLt; have hidLtN : (g 3).toNat < 20971519 := S.hidLt
        rw [← readU32ListFrom_eq_of_memAgreeOn hcore 0 _ (by omega) (by omega) (by omega)] at hl; exact hltL l hl
    hDeclLo := fun sl hsl => by
      dsimp only at hsl ⊢; rw [hg40] at hsl; rw [hrEnv sl hsl, hg3]; intro hne; have hlt := (S.f3.arena.env_ht_sound sl hsl hne).1
      rw [hrDecl _ 8 hlt (by decide), hrDecl _ 12 hlt (by decide)]; exact S.hDeclLo sl hsl hne }
  exact ⟨arenaBudget_of_whnf_scratch_mod B hsz hmem hg, hS',
    ⟨fun _ h => ⟨by simpa [hS', hF3', A', ArenaValid.of_whnf_scratch_mod] using h, rfl⟩,
     fun _ h => ⟨by simpa [hS', hF3', A', ArenaValid.of_whnf_scratch_mod] using h, rfl⟩⟩⟩

-- 2. Exact Decodes & Leaf Helpers for `$r2_is_def_eq_cached` (`spec_205`)

set_option maxRecDepth 32768 in
theorem decode_r2_is_def_eq_cached_eq : Decode.decodeBody spec_205.rawBytes = some body_r2_is_def_eq_cached := rfl

private theorem decode_r2_ctx_for2_prefix :
    ∃ rest : List Instr, Decode.decodeBody spec_122.rawBytes = some ⟨3, [.globalGet 6, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []] ++ rest⟩ := ⟨_, rfl⟩

private theorem r2_ctx_for2_empty_triple {m : ByteMem} {g : Nat → UInt32} (a b : UInt32) (hg6 : g 6 = 0) :
    ∃ body : FuncBody, Decode.decodeBody spec_122.rawBytes = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [a, b], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m)) := by
  obtain ⟨rest, hdec⟩ := decode_r2_ctx_for2_prefix; refine ⟨_, hdec, ?_⟩
  rintro _ rfl; simp only [List.cons_append, List.nil_append]; unfold FuncPost
  apply wp_globalGet; rw [hg6]; apply wp_i32Eqz; apply wp_ifElse_true (by decide); apply wp_i32Const; apply wp_ret
  exact ⟨Or.inr rfl, rfl, rfl, rfl⟩

private theorem stat_inc_low2C_triple {m : ByteMem} {g : Nat → UInt32} (addr : UInt32)
    (hlo : 0x18 ≤ addr.toNat) (hhi : addr.toNat + 4 ≤ 0x2C) (hsz : Kernel.memSizeBytes ≤ m.sizeBytes) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [addr], g, m, []⟩)
      [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]
      (FuncPost (fun st' => st'.stack = [] ∧ st'.globals = g ∧ st'.mem.sizeBytes = m.sizeBytes ∧
        ∀ x : UInt32, (x.toNat < 0x18 ∨ 0x2C ≤ x.toNat) → st'.mem.read8 x = m.read8 x)) := by
  rintro _ rfl; unfold FuncPost; have hms : Kernel.memSizeBytes = 2147483648 := rfl
  apply wp_localGet; apply wp_localGet; wasm_norm; apply wp_i32Load0 (by omega); apply wp_i32Const; apply wp_i32Add
  apply wp_i32Store0 (by omega); intro m1 hm1; apply wp_nil
  exact ⟨Or.inl rfl, rfl, rfl, ByteMem.store32_sizeBytes hm1, fun x hx =>
    ByteMem.read8_store32_disjoint hm1 (by omega) (by omega)⟩

-- 3. Pointer-Identical Fast Path (`e1 = e2`, Zero Allocations, Zero Callee Contracts)

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$r2_is_def_eq_cached` (`spec_205`) Pointer-Identical Fast Path**:
    when `e1 = e2` and `m.read32 56 = 0` (unbounded heartbeat), returns `[1]` immediately
    with zero arena allocations and zero callee contracts. -/
theorem r2_is_def_eq_cached_refl_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    (e isTypes : UInt32) (h56 : m.read32 56 = 0) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e, e, isTypes], g, m, []⟩)
      body_r2_is_def_eq_cached.instrs
      (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena)) := by
  have h7 : allKernelEnv FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } := rfl
  rintro _ rfl; unfold body_r2_is_def_eq_cached FuncPost; dsimp only; have hms : Kernel.memSizeBytes = 2147483648 := rfl
  apply wp_i32Const
  refine wp_call h7 decode_stat_inc (by rfl) (stat_inc_low2C_triple 28 (by decide) (by decide) S.f3.arena.mem_size _ rfl) ?_
  rintro st1 ⟨_, hg1, hsz1, hmem1⟩; rw [hg1]; refine ⟨[], by simp [takeResults], ?_⟩
  have hscr1 : ∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → st1.mem.read8 x = m.read8 x := fun x hx =>
    hmem1 x (by unfold WhnfScratchRegion at hx; omega)
  obtain ⟨B1, S1, hMono1⟩ := completeState_of_whnf_scratch_mod S B hsz1 hscr1 (fun _ _ _ _ _ => rfl)
  have h56' : st1.mem.read32 56 = 0 := by
    have ⟨hcore, _, _, _, _⟩ := memAgreeOn_of_scratch hscr1
    rw [(read32_eq_of_memAgreeOn hcore (c := 56) (by decide) (by decide) (by decide)).symm, h56]
  have h56n : (56 : UInt32).toNat = 56 := rfl
  apply wp_i32Const; apply wp_i32Load0 (by rw [hsz1, h56n]; have := S.f3.arena.mem_size; omega); rw [h56']
  apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Eq; apply wp_ifElse_true (by simp [boolToU32]); apply wp_i32Const; apply wp_ret
  exact ⟨Or.inr rfl, rfl, B1, S1, hMono1⟩

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$is_def_eq_types` (`spec_204`) Pointer-Identical Fast Path** on `allKernelEnv`. -/
theorem is_def_eq_types_refl_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    (e : UInt32) (h56 : m.read32 56 = 0) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e, e], g, m, []⟩)
      body_is_def_eq_types.instrs
      (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena)) := by
  have h205 : allKernelEnv FuncId.r2_is_def_eq_cached = some spec_205 := rfl
  rintro _ rfl; unfold body_is_def_eq_types FuncPost; dsimp only
  apply wp_localGet; apply wp_localGet; apply wp_i32Const; wasm_norm
  refine wp_call h205 decode_r2_is_def_eq_cached_eq (by rfl) (r2_is_def_eq_cached_refl_allKernelEnv S B e 1 h56 _ rfl) ?_
  rintro st1 ⟨hstk1, hB1, S1, hMono1⟩; refine ⟨[1], by simp [hstk1, spec_205, takeResults], ?_⟩
  apply wp_nil; exact ⟨Or.inl rfl, rfl, hB1, S1, hMono1⟩

-- 4. 2-Way DefEq Cache Hit Path (Zero Allocations, Zero Callee Contracts)

/-- Hash set index `[0, 4096)` for normalized `(a, b)` with `ctx_key = 0`. -/
def defEqHashSetIdx (a b : UInt32) : UInt32 :=
  let h := ((a * (0x9E3779B1 : UInt32)) ^^^ (b * (0x85EBCA6B : UInt32))) ^^^ ((0 : UInt32) * (0xC2B2AE35 : UInt32))
  (h ^^^ (h >>> 16)) &&& 4095

theorem defEqHashSetIdx_lt (a b : UInt32) : (defEqHashSetIdx a b).toNat < 4096 := by
  unfold defEqHashSetIdx; rw [UInt32.toNat_and]; have h4 : (4095 : UInt32).toNat = 4095 := rfl
  rw [h4]; exact Nat.lt_succ_of_le Nat.and_le_right

/-- Way-0 cache hit predicate for normalized `(a, b)` with `ctx_key = 0` and cached result `1` (`meta &&& 3 = 2`). -/
def DefEqWay0Hit (m : ByteMem) (g : Nat → UInt32) (e1 e2 : UInt32) : Prop :=
  let a := if e2 < e1 then e2 else e1; let b := if e2 < e1 then e1 else e2
  let slot0 := (0x37000000 : UInt32) + ((defEqHashSetIdx a b) <<< 5)
  let mval := m.read32 (slot0 + 12)
  cacheEpochValid g (mval >>> 2) = true ∧ (mval &&& 3) = 2 ∧
  m.read32 slot0 = a ∧ m.read32 (slot0 + 4) = b ∧ m.read32 (slot0 + 8) = 0

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$r2_is_def_eq_cached` (`spec_205`) DefEq Cache-Hit Path** (Way 0, `e1 ≠ e2`):
    returns `[1]` with zero arena allocations and zero callee contracts. -/
theorem r2_is_def_eq_cached_hit_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e1 e2 isTypes : UInt32} (hne : e1 ≠ e2) (he1 : e1 ≠ 0) (he2 : e2 ≠ 0)
    (h56 : m.read32 56 = 0) (hHit : DefEqWay0Hit m g e1 e2) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e1, e2, isTypes], g, m, []⟩)
      body_r2_is_def_eq_cached.instrs
      (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena)) := by
  have h7 : allKernelEnv FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } := rfl
  have h122 : allKernelEnv FuncId.r2_ctx_for2 = some spec_122 := rfl
  have hCEV : allKernelEnv FuncId.cache_epoch_valid = some { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid } := rfl
  have hDecCEV : Decode.decodeBody rawBody_cache_epoch_valid = some ⟨0,
    [.localGet 0, .globalGet 11, .i32Const 1, .i32Shl, .i32Eq, .localGet 0, .globalGet 12, .i32Const 1, .i32Shl, .i32Const 1, .i32Or, .i32Eq, .i32Or]⟩ := rfl
  rintro _ rfl; unfold body_r2_is_def_eq_cached FuncPost; dsimp only; have hms : Kernel.memSizeBytes = 2147483648 := rfl
  apply wp_i32Const
  refine wp_call h7 decode_stat_inc (by rfl) (stat_inc_low2C_triple 28 (by decide) (by decide) S.f3.arena.mem_size _ rfl) ?_
  rintro st1 ⟨_, hg1, hsz1, hmem1⟩; rw [hg1]; refine ⟨[], by simp [takeResults], ?_⟩
  have hscr1 : ∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → st1.mem.read8 x = m.read8 x := fun x hx => hmem1 x (by unfold WhnfScratchRegion at hx; omega)
  obtain ⟨B1, S1, hMono1⟩ := completeState_of_whnf_scratch_mod S B hsz1 hscr1 (fun _ _ _ _ _ => rfl)
  have h56' : st1.mem.read32 56 = 0 := by
    have ⟨hcore, _, _, _, _⟩ := memAgreeOn_of_scratch hscr1
    rw [(read32_eq_of_memAgreeOn hcore (c := 56) (by decide) (by decide) (by decide)).symm, h56]
  have h56n : (56 : UInt32).toNat = 56 := rfl
  apply wp_i32Const; apply wp_i32Load0 (by rw [hsz1, h56n]; have := S.f3.arena.mem_size; omega); rw [h56']
  apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Eq; apply wp_ifElse_false (by simp [beq_false_of_ne hne, boolToU32]); apply wp_nil
  apply wp_localGet; apply wp_i32Eqz; apply wp_localGet; apply wp_i32Eqz; apply wp_i32Or; wasm_norm
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_ifElse_false (by simp [beq_false_of_ne he1, beq_false_of_ne he2, boolToU32]); apply wp_nil
  let a := if e2 < e1 then e2 else e1; let b := if e2 < e1 then e1 else e2
  have hSwap : WasmWP allKernelEnv
      [.localGet 0, .localGet 1, .i32GtU, .ifElse .empty [.localGet 0, .localSet 10, .localGet 1, .localSet 0, .localGet 10, .localSet 1] []]
      ⟨setAt (initLocals [e1, e2, isTypes]) 10 0, g, st1.mem, []⟩
      (fun c stS => c = .normal ∧ stS.stack = [] ∧ stS.globals = g ∧ stS.mem = st1.mem ∧ stS.locals 0 = a ∧ stS.locals 1 = b) := by
    apply wp_localGet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32GtU
    by_cases hgt : e2 < e1
    · apply wp_ifElse_true (by simp [hgt, boolToU32])
      apply wp_localGet; apply wp_localSet; apply wp_localGet; apply wp_localSet; apply wp_localGet; apply wp_localSet; apply wp_nil; apply wp_nil
      exact ⟨rfl, rfl, rfl, rfl, by simp [a, hgt, setAt, initLocals], by simp [b, hgt, setAt, initLocals]⟩
    · apply wp_ifElse_false (by simp [hgt, boolToU32]); apply wp_nil; apply wp_nil
      exact ⟨rfl, rfl, rfl, rfl, by simp [a, hgt, setAt, initLocals], by simp [b, hgt, setAt, initLocals]⟩
  refine wp_seq (is1 := [.localGet 0, .localGet 1, .i32GtU, .ifElse .empty [.localGet 0, .localSet 10, .localGet 1, .localSet 0, .localGet 10, .localSet 1] []]) (wp_conseq hSwap ?_)
  rintro c ⟨slS, gS, mS, ssS⟩ ⟨rfl, hssS, hgS, hmS, hl0, hl1⟩
  dsimp only at hssS hgS hmS hl0 hl1; cases hssS; cases hgS; cases hmS
  apply wp_localGet; apply wp_localGet; rw [hl0, hl1]
  obtain ⟨bodyC2, hDecC2, hC2Tr⟩ := r2_ctx_for2_empty_triple (m := st1.mem) (g := g) a b B1.lctxEmpty
  refine wp_call h122 hDecC2 (by rfl) (hC2Tr _ rfl) ?_
  rintro stC2 ⟨hstkC2, hgC2, hmC2⟩; rw [hgC2, hmC2]; refine ⟨[0], by simp [hstkC2, spec_122, takeResults], ?_⟩
  apply wp_localSet; apply wp_globalGet; apply wp_localSet
  apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_i32Xor
  apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_i32Xor; apply wp_localSet
  apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU; apply wp_i32Xor; apply wp_i32Const; apply wp_i32And; apply wp_localSet
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
  apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0, hl1]
  have h16s : (16 : UInt32) &&& 31 = 16 := (by decide); have h5s : (5 : UInt32) &&& 31 = 5 := (by decide); have h2s : (2 : UInt32) &&& 31 = 2 := (by decide)
  let sIdx := defEqHashSetIdx a b; let slot0 := (0x37000000 : UInt32) + (sIdx <<< 5)
  have hltS : sIdx.toNat < 4096 := defEqHashSetIdx_lt a b
  have hSlotNat : slot0.toNat = 0x37000000 + sIdx.toNat * 32 := by
    unfold slot0; rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
    have h5n : (5 : UInt32).toNat % 32 = 5 := (by decide); have h37 : (0x37000000 : UInt32).toNat = 0x37000000 := (by decide)
    rw [h5n, h37, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
  have hSlotEq : (0x37000000 : UInt32) + (((a * (0x9E3779B1 : UInt32) ^^^ b * (0x85EBCA6B : UInt32) ^^^ (0 : UInt32) * (0xC2B2AE35 : UInt32)) ^^^
      (a * (0x9E3779B1 : UInt32) ^^^ b * (0x85EBCA6B : UInt32) ^^^ (0 : UInt32) * (0xC2B2AE35 : UInt32)) >>> (16 : UInt32)) &&& (4095 : UInt32)) <<< (5 : UInt32) = slot0 := rfl
  have hReadSlot : ∀ off : UInt32, off.toNat ≤ 12 → st1.mem.read32 (slot0 + off) = m.read32 (slot0 + off) := by
    intro off hoff
    have hdisj : ∀ k : UInt32, k.toNat < 4 → st1.mem.read8 (slot0 + off + k) = m.read8 (slot0 + off + k) := fun k hk =>
      hmem1 _ (Or.inr (by rw [UInt32.toNat_add, UInt32.toNat_add, hSlotNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
    unfold ByteMem.read32; have h0 := hdisj 0 (by decide); simp only [UInt32.add_zero] at h0
    rw [h0, hdisj 1 (by decide), hdisj 2 (by decide), hdisj 3 (by decide)]
  obtain ⟨hEp, hMeta2, hK0, hK1, hK2⟩ := hHit
  have h4n : (4 : UInt32).toNat = 4 := rfl; have h8n : (8 : UInt32).toNat = 8 := rfl; have h12n : (12 : UInt32).toNat = 12 := rfl
  apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h16s, h5s, hSlotEq]
  apply wp_i32Load_add (by omega) (by rw [hsz1]; have := S.f3.arena.mem_size; omega); rw [hReadSlot 12 (by decide)]
  apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32ShrU; rw [h2s]
  refine wp_call hCEV hDecCEV (by rfl) (cache_epoch_valid_triple allKernelEnv _ g st1.mem _ rfl) ?_
  rintro stE ⟨hstkE, hgE, hmE⟩; rw [hEp] at hstkE; rw [hgE, hmE]; refine ⟨[1], by simp [hstkE, boolToU32, takeResults], ?_⟩
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32And; rw [hMeta2]
  apply wp_i32Const; apply wp_i32Ne; apply wp_i32And
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Load0 (by rw [hsz1]; have := S.f3.arena.mem_size; omega)
  have hR0 : st1.mem.read32 slot0 = a := by simpa only [UInt32.add_zero] using (hReadSlot 0 (by decide)).trans (by simpa using hK0)
  rw [hR0]; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0]; apply wp_i32Eq
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by rw [hsz1]; have := S.f3.arena.mem_size; omega); rw [hReadSlot 4 (by decide), hK1]
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl1]; apply wp_i32Eq
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by rw [hsz1]; have := S.f3.arena.mem_size; omega); rw [hReadSlot 8 (by decide), hK2]
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Eq
  apply wp_i32And; apply wp_i32And; apply wp_i32And
  apply wp_ifElse_true (by simp [b, boolToU32])
  apply wp_i32Const
  refine wp_call h7 decode_stat_inc (by rfl) (stat_inc_low2C_triple 32 (by decide) (by decide) S1.f3.arena.mem_size _ rfl) ?_
  rintro st2 ⟨_, hg2, hsz2, hmem2⟩; rw [hg2]; refine ⟨[], by simp [takeResults], ?_⟩
  have hscr2 : ∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → st2.mem.read8 x = st1.mem.read8 x := fun x hx => hmem2 x (by unfold WhnfScratchRegion at hx; omega)
  obtain ⟨B2, S2, hMono2⟩ := completeState_of_whnf_scratch_mod S1 B1 hsz2 hscr2 (fun _ _ _ _ _ => rfl)
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32And; rw [hMeta2]
  apply wp_i32Const; apply wp_i32Sub; apply wp_ret
  exact ⟨Or.inr trivial, rfl, B2, S2, hMono1.trans hMono2⟩

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$is_def_eq_types` (`spec_204`) DefEq Cache-Hit Path** (Way 0) on `allKernelEnv`. -/
theorem is_def_eq_types_hit_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e1 e2 : UInt32} (hne : e1 ≠ e2) (he1 : e1 ≠ 0) (he2 : e2 ≠ 0)
    (h56 : m.read32 56 = 0) (hHit : DefEqWay0Hit m g e1 e2) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e1, e2], g, m, []⟩)
      body_is_def_eq_types.instrs
      (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena)) := by
  have h205 : allKernelEnv FuncId.r2_is_def_eq_cached = some spec_205 := rfl
  rintro _ rfl; unfold body_is_def_eq_types FuncPost; dsimp only
  apply wp_localGet; apply wp_localGet; apply wp_i32Const; wasm_norm
  refine wp_call h205 decode_r2_is_def_eq_cached_eq (by rfl) (r2_is_def_eq_cached_hit_allKernelEnv S B hne he1 he2 h56 hHit _ rfl) ?_
  rintro st1 ⟨hstk1, hB1, S1, hMono1⟩; refine ⟨[1], by simp [hstk1, spec_205, takeResults], ?_⟩
  apply wp_nil; exact ⟨Or.inl rfl, rfl, hB1, S1, hMono1⟩

end Proofs.Completeness
