import Proofs.Completeness.DeclComplete
import Proofs.KernelWitness.WitnessAsts
import Generated.AllKernelBytes

/-!
  `Proofs.Completeness.AuditDischarge` — Wave 25 Real-Bytecode Discharge on
  `Generated.All.allKernelEnv` & Candid `C1` Audit.

  **Wave 25 Status of `C1` (`TypingCompletenessContractsMono` over `ArenaMono` + `ArenaBudget`)**:
  1. **Framing**: Relaxed from `st'.globals = g ∧ exprValid = exprValid` to monotone
     `ArenaMono` + `ArenaBudget` + `SubVerticalNonTyping` (`subVertical_allKernelEnv`, 0 axioms).
  2. **`declAllocSpec`**: DISCHARGED on `allKernelEnv` & `verticalEnv`.
  3. **`ensureSortComplete`**: DISCHARGED for `$ensure_sort`'s own bytecode over `ArenaMono`
     + `ArenaBudget` (0 `hlvlSigned`), and ZERO-CONTRACT DISCHARGED on syntactic `.sort u` on
     `allKernelEnv` (`ensureSortComplete_sort_mono_allKernelEnv`).
     Open: `$whnf` completeness on arbitrary Core DTT terms def-eq to `.sort u`.
  4. **`inferTypeComplete`**: ZERO-CONTRACT DISCHARGED on cache-hit path for any `tag ≥ 2`
     expr on `allKernelEnv` (`inferTypeComplete_cache_hit_mono_allKernelEnv`).
     Open: cache-miss paths (`Sort`, `Const`, `App`, `Lam`, `ForallE`, `LetE`).
  5. **`verifyPairComplete`**: PARTIALLY DISCHARGED on non-`(Lam, ForallE)` pairs on
     `allKernelEnv` (`verifyPairComplete_nonlam_mono_allKernelEnv`).
     Open: fused `(Lam, ForallE)` loop, `$is_def_eq_types`, general `$infer_type`/`$whnf`.
  **Verdict**: `C1` remains `OPEN` with the exact remaining sub-contracts listed above.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.KernelWitness

-- =============================================================================
-- 1. Field 1 (`declAllocSpec`): Discharged on `allKernelEnv` & `verticalEnv`
-- =============================================================================

set_option maxRecDepth 8192 in
/-- `TypingCompletenessContracts.declAllocSpec` holds on real `Generated.All.allKernelEnv`. -/
theorem declAllocSpec_allKernelEnv :
    allKernelEnv FuncId.chk_decl_alloc =
      some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc } := rfl

/-- `TypingCompletenessContracts.declAllocSpec` holds on `verticalEnv`. -/
theorem declAllocSpec_verticalEnv :
    verticalEnv FuncId.chk_decl_alloc =
      some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc } := rfl

-- =============================================================================
-- 2. Field 2 (`ensureSortComplete`): Wave 24 Legacy + Wave 25 `ArenaMono` Discharge
-- =============================================================================

/-- Legacy Wave 24 syntactic-`Sort` discharge (preserved for `CheckAxioms.lean`). -/
theorem ensureSortComplete_sort_fast
    {envM : ModuleEnv}
    (h123 : envM 123 = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag })
    (h183 : envM FuncId.whnf_eval = some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval })
    (h185 : envM FuncId.whnf = some { numParams := 1, numResults := 1, rawBytes := rawBody_whnf })
    (h206 : envM FuncId.chk_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag })
    (h207 : envM FuncId.chk_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a })
    {m g env} (S : CompleteState m g env) {ty : UInt32} {u : VLevel}
    (htyV : S.f3.arena.exprValid ty)
    (htySort : S.f3.arena.denoteExpr ty = .sort u)
    (hlvlSigned : (m.read32 (exprAddr ty + 4)).toNat < 2 ^ 31) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [ty], g, m, []⟩)
      ensureSortInstrs
      (FuncPost (fun st' =>
        ∃ lvl : UInt32, st'.stack = [lvl] ∧ ¬(toInt32 lvl < 0) ∧
        st'.globals = g ∧ memAgreeOn m st'.mem 0x2C 0x35000000 ∧
        st'.mem.sizeBytes = m.sizeBytes ∧
        ∃ S1 : CompleteState st'.mem g env,
          S1.f3.arena.exprValid = S.f3.arena.exprValid ∧
          S1.f3.arena.denoteExpr = S.f3.arena.denoteExpr ∧
          S1.f3.arena.lvlValid = S.f3.arena.lvlValid ∧
          S1.f3.arena.denoteLevel = S.f3.arena.denoteLevel)) := by
  rintro _ rfl
  have htyBeqF : (ty == 0) = false := beq_false_of_ne (S.f3.arena.expr_valid_ne0 ty htyV)
  have hspec := S.f3.arena.expr_node_spec ty htyV; rw [htySort] at hspec
  have htag : m.read32 (exprAddr ty + 0) = 2 := by simpa using hspec.1
  have hfast : WhnfFastPath (S.f3.arena.denoteExpr ty) := Or.inr (Or.inl (by rw [htySort]; rfl))
  have hwhnfTr : WasmTriple envM (fun st => st = ⟨initLocals [ty], g, m, []⟩) whnfInstrs
      (FuncPost (fun st' => st'.stack = [ty] ∧ st'.globals = g ∧ st'.mem = m)) := by
    rintro _ rfl; unfold whnfInstrs; apply wp_localGet; wasm_norm; apply wp_i32Const
    wasm_call h183 Proofs.KernelWitness.dec_183
      (whnf_eval_fast_triple (allowDelta := 1) h123 S.f3.arena htyV hfast Proofs.KernelWitness.dec_183)
    · rfl
    · rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hstk1, hg1, hm1]; refine ⟨[ty], rfl, ?_⟩
      apply wp_nil; exact ⟨Or.inl rfl, rfl, rfl, rfl⟩
  unfold ensureSortInstrs; apply wp_localGet; wasm_norm; apply wp_i32Eqz; wasm_norm
  apply wp_ifElse
  · intro h; simp [boolToU32, htyBeqF] at h
  · intro _; apply wp_nil; dsimp only; apply wp_localGet; wasm_norm
    wasm_call h185 decode_whnf hwhnfTr
    · rfl
    · rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hstk1, hg1, hm1]; refine ⟨[ty], rfl, ?_⟩
      apply wp_localSet; apply wp_localGet; wasm_norm; apply wp_i32Eqz; wasm_norm
      apply wp_ifElse
      · intro h; simp [boolToU32, htyBeqF] at h
      · intro _; apply wp_nil; dsimp only; apply wp_localGet; wasm_norm
        wasm_call h206 decode_chk_expr_tag (chk_expr_field_triple' S.f3.arena htyV (Or.inl ⟨rfl, rfl⟩))
        · rfl
        · rintro st2 ⟨hstk2, hg2, hm2⟩; rw [hstk2, hg2, hm2, htag]; refine ⟨[2], rfl, ?_⟩
          apply wp_i32Const; apply wp_i32Eq; wasm_norm
          apply wp_ifElse
          · intro _; apply wp_localGet; wasm_norm
            wasm_call h207 decode_chk_expr_a (chk_expr_field_triple' S.f3.arena htyV (Or.inr ⟨rfl, rfl⟩))
            · rfl
            · rintro st3 ⟨hstk3, hg3, hm3⟩; rw [hstk3, hg3, hm3]
              refine ⟨[m.read32 (exprAddr ty + 4)], rfl, ?_⟩; apply wp_ret
              have hnonneg : ¬(toInt32 (m.read32 (exprAddr ty + 4)) < 0) := by unfold toInt32; split <;> omega
              exact ⟨Or.inr rfl, m.read32 (exprAddr ty + 4), rfl, hnonneg, rfl,
                fun _ _ _ => rfl, rfl, S, rfl, rfl, rfl, rfl⟩
          · intro h; cases h

set_option maxRecDepth 8192 in
/-- Direct instantiation of `ensureSortComplete_sort_fast` on real `Generated.All.allKernelEnv`. -/
theorem ensureSortComplete_sort_fast_allKernelEnv
    {m g env} (S : CompleteState m g env) {ty : UInt32} {u : VLevel}
    (htyV : S.f3.arena.exprValid ty) (htySort : S.f3.arena.denoteExpr ty = .sort u)
    (hlvlSigned : (m.read32 (exprAddr ty + 4)).toNat < 2 ^ 31) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [ty], g, m, []⟩) ensureSortInstrs
      (FuncPost (fun st' =>
        ∃ lvl : UInt32, st'.stack = [lvl] ∧ ¬(toInt32 lvl < 0) ∧
        st'.globals = g ∧ memAgreeOn m st'.mem 0x2C 0x35000000 ∧ st'.mem.sizeBytes = m.sizeBytes ∧
        ∃ S1 : CompleteState st'.mem g env,
          S1.f3.arena.exprValid = S.f3.arena.exprValid ∧ S1.f3.arena.denoteExpr = S.f3.arena.denoteExpr ∧
          S1.f3.arena.lvlValid = S.f3.arena.lvlValid ∧ S1.f3.arena.denoteLevel = S.f3.arena.denoteLevel)) :=
  ensureSortComplete_sort_fast rfl rfl rfl rfl rfl S htyV htySort hlvlSigned

set_option maxRecDepth 8192 in
/-- **Wave 25 Zero-Contract Real-Bytecode Discharge of `ensureSortComplete` on Syntactic `Sort u`**
    over `ArenaMono` + `ArenaBudget` on real `Generated.All.allKernelEnv` (0 `hlvlSigned`). -/
theorem ensureSortComplete_sort_mono_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env)
    (B : ArenaBudget m g lRem eRem dRem) {ty : UInt32} {u : VLevel}
    (htyV : S.f3.arena.exprValid ty) (htySort : S.f3.arena.denoteExpr ty = .sort u) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [ty], g, m, []⟩) ensureSortInstrs
      (FuncPost (fun st' =>
        ∃ lvl : UInt32, st'.stack = [lvl] ∧ ¬(toInt32 lvl < 0) ∧
        ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env,
          ArenaMono S.f3.arena S1.f3.arena ∧
          S1.f3.arena.lvlValid lvl ∧ S1.f3.arena.denoteLevel lvl = u)) := by
  have h123 : allKernelEnv 123 = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := rfl
  have h183 : allKernelEnv FuncId.whnf_eval = some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval } := rfl
  have hfast : WhnfFastPath (S.f3.arena.denoteExpr ty) := Or.inr (Or.inl (by rw [htySort]; rfl))
  refine ensureSortComplete_of_whnf_sort subVertical_allKernelEnv S htyV ?_
  rintro _ rfl; unfold whnfInstrs; apply wp_localGet; wasm_norm; apply wp_i32Const
  wasm_call h183 Proofs.KernelWitness.dec_183
    (whnf_eval_fast_triple (allowDelta := 1) h123 S.f3.arena htyV hfast Proofs.KernelWitness.dec_183)
  · rfl
  · rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hstk1, hg1, hm1]; refine ⟨[ty], rfl, ?_⟩
    apply wp_nil; exact ⟨Or.inl rfl, ty, rfl, B, S, ArenaMono.refl S.f3.arena, htyV, htySort⟩

-- =============================================================================
-- 3. Field 3 (`inferTypeComplete`): Cache-Hit Real-Bytecode Discharge on `allKernelEnv`
-- =============================================================================

/-- Preserving `CompleteState` and `ArenaBudget` across low-memory stat counter writes
    (`memAgreeOn m m' 0x2C 0x62800000`). -/
private theorem completeState_of_stat_write {m m' : ByteMem} {g : Nat → UInt32} {env : VEnv}
    {l e d : Nat} (S : CompleteState m g env) (B : ArenaBudget m g l e d)
    (hsz : m'.sizeBytes = m.sizeBytes) (hag : memAgreeOn m m' 0x2C 0x62800000) :
    ArenaBudget m' g l e d ∧
    ∃ S' : CompleteState m' g env, ArenaMono S.f3.arena S'.f3.arena := by
  have h60 : m'.read32 60 = m.read32 60 :=
    (read32_eq_of_memAgreeOn hag (c := 60) (by decide) (by decide) (by decide)).symm
  have hB' : ArenaBudget m' g l e d := {
    memSize := by rw [hsz]; exact B.memSize, lvlCap := B.lvlCap, lvlNoRehash := B.lvlNoRehash,
    lvlMaskLe := B.lvlMaskLe, exprCap := B.exprCap, exprNoRehash := B.exprNoRehash,
    exprMaskLe := B.exprMaskLe, declCap := B.declCap, declNoGrow := B.declNoGrow,
    envMaskLe := B.envMaskLe, persistent := B.persistent, lctxEmpty := B.lctxEmpty,
    clean60 := by rw [h60]; exact B.clean60, g5Pos := B.g5Pos, gInit := B.gInit }
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  let hA' : ArenaValid m' g env [] :=
    S.f3.arena.preserveDisjoint hsz
      (fun x h1 h2 => hag x h1 (by omega)) (fun x h1 h2 => hag x (by omega) (by omega))
      (fun x h1 h2 => hag x (by omega) h2)
      (fun s hs => by
        have hca : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
          rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
          have h4 : (4 : UInt32).toNat % 32 = 4 := (by decide); have h36 : (0x36000000 : UInt32).toNat = 0x36000000 := (by decide)
          rw [h4, h36, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
        have hce : ∀ off : UInt32, off.toNat ≤ 12 → m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) =
            m.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) := fun off hoff =>
          (read32_eq_of_memAgreeOn hag (c := (0x36000000 : UInt32) + (s <<< 4) + off)
            (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
            (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
            (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
        have h0 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4)) = m.read32 ((0x36000000 : UInt32) + (s <<< 4)) := by
          simpa using hce 0 (by decide)
        dsimp only; rw [h0, hce 4 (by decide), hce 8 (by decide), hce 12 (by decide)]
        intro heV hep hlk hfl
        have hr2 := r2CtxForKey_eq_of_memAgreeOn (S.f3.arena.expr_valid_lt _ heV) S.f3.arena.lctx_sp_bound
          (fun x h1 h2 => hag x h1 (by omega)) (fun x h1 h2 => hag x (by omega) (by omega))
        rw [hr2] at hlk
        exact S.f3.arena.infer_cache_sound s hs heV hep hlk hfl)
  let hF3' : F3KernelState m' g env := {
    arena := hA', validEnv := S.f3.validEnv, hgInit := S.f3.hgInit,
    hclean60 := by rw [h60]; exact S.f3.hclean60,
    hdidLtCnt := fun sl hsl => by
      have hml := B.envMaskLe; have ha := envHtAddr_toNat sl (by omega)
      rw [(read32_eq_of_memAgreeOn hag (c := envHtAddr sl) (by omega) (by omega) (by omega)).symm]
      exact S.f3.hdidLtCnt sl hsl,
    hAuxDisjExpr := fun e he n ls hde => by
      have hlt := S.f3.arena.expr_valid_lt e he; have hea := exprAddr_toNat e hlt; have hmax : exprMaxEntries = 20971519 := rfl
      have h8 : (exprAddr e + 8).toNat = 0x06800000 + e.toNat * 32 + 8 := by rw [UInt32.toNat_add, hea]; have : (8 : UInt32).toNat = 8 := rfl; omega
      have h12 : (exprAddr e + 12).toNat = 0x06800000 + e.toNat * 32 + 12 := by rw [UInt32.toNat_add, hea]; have : (12 : UInt32).toNat = 12 := rfl; omega
      rw [(read32_eq_of_memAgreeOn hag (c := exprAddr e + 8) (by omega) (by omega) (by omega)).symm,
          (read32_eq_of_memAgreeOn hag (c := exprAddr e + 12) (by omega) (by omega) (by omega)).symm]
      exact S.f3.hAuxDisjExpr e he n ls hde,
    hAuxDisjDecl := fun sl hsl => by
      have hml := B.envMaskLe; have ha := envHtAddr_toNat sl (by omega); dsimp only
      rw [(read32_eq_of_memAgreeOn hag (c := envHtAddr sl) (by omega) (by omega) (by omega)).symm]
      intro hne; have hlt := (S.f3.arena.env_ht_sound sl hsl hne).1
      have hda := declAddr_toNat _ hlt; have hdmax : declMaxEntries = 524287 := rfl
      have h8 : (declAddr (m.read32 (envHtAddr sl)) + 8).toNat = 0x32800000 + (m.read32 (envHtAddr sl)).toNat * 64 + 8 := by
        rw [UInt32.toNat_add, hda]; have : (8 : UInt32).toNat = 8 := rfl; omega
      have h12 : (declAddr (m.read32 (envHtAddr sl)) + 12).toNat = 0x32800000 + (m.read32 (envHtAddr sl)).toNat * 64 + 12 := by
        rw [UInt32.toNat_add, hda]; have : (12 : UInt32).toNat = 12 := rfl; omega
      rw [(read32_eq_of_memAgreeOn hag (c := declAddr _ + 8) (by omega) (by omega) (by omega)).symm,
          (read32_eq_of_memAgreeOn hag (c := declAddr _ + 12) (by omega) (by omega) (by omega)).symm]
      exact S.f3.hAuxDisjDecl sl hsl hne }
  let hS' : CompleteState m' g env := {
    f3 := hF3', hidNe0 := S.hidNe0, hidLt := S.hidLt, hfresh := S.hfresh,
    hg18Pow2 := S.hg18Pow2, hg40Pow2 := S.hg40Pow2,
    hfmaxAll := fun e he => by
      have hlt := S.f3.arena.expr_valid_lt e he; have hea := exprAddr_toNat e hlt; have hmax : exprMaxEntries = 20971519 := rfl
      have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; omega
      unfold FmaxBitInv
      rw [(read32_eq_of_memAgreeOn hag (c := exprAddr e + 28) (by omega) (by omega) (by omega)).symm]
      exact S.hfmaxAll e he,
    hlvlOcc := by
      have heq : lvlHtOccupied m' (g 18) = lvlHtOccupied m (g 18) := by
        unfold lvlHtOccupied; apply List.countP_congr; intro i hi; rw [List.mem_range] at hi
        have hml18 := B.lvlMaskLe; have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        have ha := lvlHtAddr_toNat (UInt32.ofNat i) (by omega)
        rw [(read32_eq_of_memAgreeOn hag (c := lvlHtAddr (UInt32.ofNat i)) (by omega) (by omega) (by omega)).symm]
      rw [heq]; exact S.hlvlOcc,
    henvOcc := by
      have heq : envHtOccupied m' (g 40) = envHtOccupied m (g 40) := by
        unfold envHtOccupied; apply List.countP_congr; intro i hi; rw [List.mem_range] at hi
        have hml40 := B.envMaskLe; have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        have ha := envHtAddr_toNat (UInt32.ofNat i) (by omega)
        rw [(read32_eq_of_memAgreeOn hag (c := envHtAddr (UInt32.ofNat i)) (by omega) (by omega) (by omega)).symm]
      rw [heq]; exact S.henvOcc,
    hSortL1Fresh := fun id hid1 hid2 => by
      have ha := sortL1Addr_toNat id hid2
      rw [(read32_eq_of_memAgreeOn hag (c := sortL1Addr id) (by omega) (by omega) (by omega)).symm]
      exact S.hSortL1Fresh id hid1 hid2,
    hInferFresh := fun id hid s hs => by
      have hca : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
        rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
        have h4 : (4 : UInt32).toNat % 32 = 4 := (by decide); have h36 : (0x36000000 : UInt32).toNat = 0x36000000 := (by decide)
        rw [h4, h36, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
      have h12 : ((0x36000000 : UInt32) + (s <<< 4) + 12).toNat = 0x36000000 + s.toNat * 16 + 12 := by
        rw [UInt32.toNat_add, hca]; have : (12 : UInt32).toNat = 12 := rfl; omega
      dsimp only
      rw [(read32_eq_of_memAgreeOn hag (c := (0x36000000 : UInt32) + (s <<< 4)) (by omega) (by omega) (by omega)).symm,
          (read32_eq_of_memAgreeOn hag (c := (0x36000000 : UInt32) + (s <<< 4) + 12) (by omega) (by omega) (by omega)).symm]
      exact S.hInferFresh id hid s hs,
    hConstLo := fun e he n ls hde => by
      have hlt := S.f3.arena.expr_valid_lt e he; have hea := exprAddr_toNat e hlt; have hmax : exprMaxEntries = 20971519 := rfl
      have h8 : (exprAddr e + 8).toNat = 0x06800000 + e.toNat * 32 + 8 := by rw [UInt32.toNat_add, hea]; have : (8 : UInt32).toNat = 8 := rfl; omega
      have h12 : (exprAddr e + 12).toNat = 0x06800000 + e.toNat * 32 + 12 := by rw [UInt32.toNat_add, hea]; have : (12 : UInt32).toNat = 12 := rfl; omega
      dsimp only
      rw [(read32_eq_of_memAgreeOn hag (c := exprAddr e + 8) (by omega) (by omega) (by omega)).symm,
          (read32_eq_of_memAgreeOn hag (c := exprAddr e + 12) (by omega) (by omega) (by omega)).symm]
      rcases S.hConstLo e he n ls hde with h0 | ⟨hlo, hhi, hltL⟩
      · exact Or.inl h0
      · refine Or.inr ⟨hlo, hhi, fun l hl => ?_⟩
        have he3 := exprAddr_toNat (g 3) S.hidLt; have hidLtN : (g 3).toNat < 20971519 := S.hidLt
        rw [← readU32ListFrom_eq_of_memAgreeOn hag 0 _ (by omega) (by omega) (by omega)] at hl
        exact hltL l hl,
    hDeclLo := fun sl hsl => by
      have hml := B.envMaskLe; have ha := envHtAddr_toNat sl (by omega); dsimp only
      rw [(read32_eq_of_memAgreeOn hag (c := envHtAddr sl) (by omega) (by omega) (by omega)).symm]
      intro hne; have hlt := (S.f3.arena.env_ht_sound sl hsl hne).1
      have hda := declAddr_toNat _ hlt; have hdmax : declMaxEntries = 524287 := rfl
      have h8 : (declAddr (m.read32 (envHtAddr sl)) + 8).toNat = 0x32800000 + (m.read32 (envHtAddr sl)).toNat * 64 + 8 := by
        rw [UInt32.toNat_add, hda]; have : (8 : UInt32).toNat = 8 := rfl; omega
      have h12 : (declAddr (m.read32 (envHtAddr sl)) + 12).toNat = 0x32800000 + (m.read32 (envHtAddr sl)).toNat * 64 + 12 := by
        rw [UInt32.toNat_add, hda]; have : (12 : UInt32).toNat = 12 := rfl; omega
      rw [(read32_eq_of_memAgreeOn hag (c := declAddr _ + 8) (by omega) (by omega) (by omega)).symm,
          (read32_eq_of_memAgreeOn hag (c := declAddr _ + 12) (by omega) (by omega) (by omega)).symm]
      exact S.hDeclLo sl hsl hne }
  exact ⟨hB', hS', ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩⟩

/-- Real-bytecode triple for `$stat_inc(addr)` when `addr + 4 ≤ 0x2C`. -/
private theorem stat_inc_low_triple {envM : ModuleEnv} {m : ByteMem} {g : Nat → UInt32}
    (addr : UInt32) (hlo : addr.toNat + 4 ≤ 0x2C) (hsz : Kernel.memSizeBytes ≤ m.sizeBytes) :
    WasmTriple envM (fun st => st = ⟨initLocals [addr], g, m, []⟩)
      [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]
      (FuncPost (fun st' => st'.stack = [] ∧ st'.globals = g ∧
        st'.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st'.mem 0x2C 0x62800000)) := by
  rintro _ rfl; unfold FuncPost
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  apply wp_localGet; apply wp_localGet; wasm_norm
  apply wp_i32Load0 (by omega); apply wp_i32Const; apply wp_i32Add
  apply wp_i32Store0 (by omega); intro m1 hm1; apply wp_nil
  refine ⟨Or.inl rfl, rfl, rfl, ByteMem.store32_sizeBytes hm1, fun x hx1 _ => ?_⟩
  exact (ByteMem.read8_store32_disjoint hm1 (by omega) (Or.inr (by omega))).symm

/-- Real-bytecode triple for `$r2_ctx_for(e)` returning `[0]` when `g 6 = 0` (`lctxEmpty`). -/
private theorem r2_ctx_for_empty_triple {envM : ModuleEnv} {m : ByteMem} {g : Nat → UInt32}
    (e : UInt32) (hg6 : g 6 = 0) :
    WasmTriple envM (fun st => st = ⟨initLocals [e], g, m, []⟩) r2CtxForInstrs
      (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold r2CtxForInstrs FuncPost
  apply wp_globalGet; rw [hg6]; apply wp_i32Eqz; apply wp_ifElse_true (by decide)
  apply wp_i32Const; apply wp_ret; exact ⟨Or.inr rfl, rfl, rfl, rfl⟩

/-- Real-bytecode triple for `$cache_epoch_valid(ep)` returning `[1]` when `cacheEpochValid g ep = true`. -/
private theorem cache_epoch_valid_true_triple {envM : ModuleEnv} {m : ByteMem} {g : Nat → UInt32}
    {ep : UInt32} (hval : cacheEpochValid g ep = true) :
    WasmTriple envM (fun st => st = ⟨initLocals [ep], g, m, []⟩)
      [.localGet 0, .globalGet 11, .i32Const 1, .i32Shl, .i32Eq,
       .localGet 0, .globalGet 12, .i32Const 1, .i32Shl, .i32Const 1, .i32Or, .i32Eq, .i32Or]
      (FuncPost (fun st' => st'.stack = [1] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold FuncPost
  apply wp_localGet; apply wp_globalGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Eq
  apply wp_localGet; apply wp_globalGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Const; apply wp_i32Or; apply wp_i32Eq
  apply wp_i32Or; apply wp_nil; wasm_norm
  unfold cacheEpochValid at hval; simp only [Bool.or_eq_true] at hval
  refine ⟨Or.inl trivial, ?_, trivial, trivial⟩
  have h1 : (1 : UInt32) &&& 31 = 1 := by decide
  rw [h1]
  rcases hval with h | h
  · rw [h]; cases (ep == (g 12 <<< 1) ||| 1) <;> decide
  · rw [h]; cases (ep == g 11 <<< 1) <;> decide

/-- Infer-type cache slot address for `(e, 0)` at `0x36000000`. -/
def inferCacheSlotAddr (e : UInt32) : UInt32 :=
  let h := (e * 0x9E3779B1) ^^^ ((0 : UInt32) * 0x85EBCA6B)
  (0x36000000 : UInt32) + ((((h ^^^ (h >>> 16)) &&& 0x3FFF) <<< 4))

private theorem inferCacheSlotAddr_bounds (e : UInt32) :
    0x36000000 ≤ (inferCacheSlotAddr e).toNat ∧ (inferCacheSlotAddr e).toNat + 16 ≤ 0x36040000 := by
  have hslotLt : (((((e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))) ^^^
      (((e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))) >>> 16)) &&& (0x3FFF : UInt32))).toNat < 16384 := by
    rw [UInt32.toNat_and]; have h3f : (0x3FFF : UInt32).toNat = 16383 := rfl; rw [h3f]
    have := Nat.and_le_right (n := (((e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))) ^^^
      (((e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))) >>> 16)).toNat) (m := 16383)
    omega
  have hca : (inferCacheSlotAddr e).toNat = 0x36000000 +
      (((((e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))) ^^^
        (((e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))) >>> 16)) &&& (0x3FFF : UInt32))).toNat * 16 := by
    unfold inferCacheSlotAddr; rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
    have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
    have h36 : (0x36000000 : UInt32).toNat = 0x36000000 := by decide
    rw [h4, h36, Nat.shiftLeft_eq]
    simp only [Nat.pow_succ, Nat.pow_zero]; omega
  omega

/-- Real-bytecode triple for `$chk_infer_cache_get(e, 0)` on a valid cache hit. -/
theorem chk_infer_cache_get_hit_triple
    {envM : ModuleEnv} (hsub : SubVerticalNonTyping envM)
    {m : ByteMem} {g : Nat → UInt32} {e : UInt32}
    (hsz : Kernel.memSizeBytes ≤ m.sizeBytes)
    (hKey0 : m.read32 (inferCacheSlotAddr e) = e)
    (hKey1 : m.read32 (inferCacheSlotAddr e + 4) = 0)
    (hEp : cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true)
    (hFlag : ¬(toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0) ∨ g 41 ≠ 0) :
    WasmTriple envM (fun st => st = ⟨initLocals [e, 0], g, m, []⟩) chkInferCacheGetInstrs
      (FuncPost (fun st' =>
        st'.stack = [m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF] ∧
        st'.globals = g ∧ st'.mem = m)) := by
  have hCEV : envM FuncId.cache_epoch_valid = some { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid } :=
    hsub.get (by decide) rfl
  rintro _ rfl; unfold chkInferCacheGetInstrs FuncPost
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  obtain ⟨hcaLo, hcaHi⟩ := inferCacheSlotAddr_bounds e
  apply wp_localGet; apply wp_i32Const; apply wp_i32Mul
  apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_i32Xor; apply wp_localSet
  apply wp_i32Const; apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU
  apply wp_i32Xor; apply wp_i32Const; apply wp_i32And; apply wp_i32Const; apply wp_i32Shl
  apply wp_i32Add; apply wp_localSet; wasm_norm
  have h16 : (16 : UInt32) &&& 31 = 16 := (by decide); have h4s : (4 : UInt32) &&& 31 = 4 := (by decide)
  have h4n : (4 : UInt32).toNat = 4 := rfl; have h8n : (8 : UInt32).toNat = 8 := rfl; have h12n : (12 : UInt32).toNat = 12 := rfl
  have hcaEq : (905969664 : UInt32) +
      ((e * (2654435761 : UInt32) ^^^ (0 : UInt32) * (2246822507 : UInt32) ^^^
        (e * (2654435761 : UInt32) ^^^ (0 : UInt32) * (2246822507 : UInt32)) >>> (16 : UInt32)) &&&
        (16383 : UInt32)) <<< (4 : UInt32) = inferCacheSlotAddr e := rfl
  apply wp_localGet; wasm_norm; rw [h16, h4s, hcaEq]
  apply wp_i32Load0 (by omega); rw [hKey0]
  apply wp_localGet; wasm_norm; apply wp_i32Eq; apply wp_ifElse_true (by simp [boolToU32])
  apply wp_localGet; wasm_norm; apply wp_i32Load_add (by omega) (by omega); rw [hKey1]
  apply wp_localGet; wasm_norm; apply wp_i32Eq
  apply wp_localGet; wasm_norm; apply wp_i32Load_add (by omega) (by omega)
  refine wp_call hCEV decode_cache_epoch_valid (by rfl) (cache_epoch_valid_true_triple hEp _ rfl) ?_
  rintro stC ⟨hstkC, hgC, hmC⟩; refine ⟨[1], by simp [hstkC, takeResults], ?_⟩; rw [hgC, hmC]
  apply wp_i32And; apply wp_ifElse_true (by simp [boolToU32])
  apply wp_localGet; wasm_norm; apply wp_i32Load_add (by omega) (by omega); apply wp_localSet
  apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32GeS; apply wp_globalGet; apply wp_i32Or
  have hFlagT : ((boolToU32 (decide (toInt32 (m.read32 (inferCacheSlotAddr e + 8)) ≥ toInt32 0)) ||| g 41) != 0) = true := by
    have h0 : toInt32 0 = 0 := rfl; rw [h0]
    have hne1 : ∀ x : UInt32, (1 : UInt32) ||| x ≠ 0 := fun x h => by
      have htb := congrArg (fun n => Nat.testBit n 0) (congrArg UInt32.toNat h)
      simp [UInt32.toNat_or] at htb
    rcases hFlag with hge | h41
    · have hge' : toInt32 (m.read32 (inferCacheSlotAddr e + 8)) ≥ 0 := by omega
      simp [hge', boolToU32, bne_iff_ne, hne1]
    · simp only [bne_iff_ne]; intro h0'
      by_cases hge : toInt32 (m.read32 (inferCacheSlotAddr e + 8)) ≥ 0
      · simp [hge, boolToU32, hne1] at h0'
      · simp [hge, boolToU32, h41] at h0'
  apply wp_ifElse_true hFlagT; apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32And; apply wp_ret
  exact ⟨Or.inr trivial, rfl, rfl, rfl⟩

/-- **Zero-Contract Real-Bytecode Discharge of `$infer_type` Cache-Hit Path** (`decode_infer_type_f3`)
    for ANY valid expression `e` with `tag ≥ 2` and a valid cache entry at `inferCacheSlotAddr e`
    over `ArenaMono` + `ArenaBudget` on ANY `SubVerticalNonTyping envM` (including `allKernelEnv`!). -/
theorem inferTypeComplete_cache_hit_mono
    {envM : ModuleEnv} (hsub : SubVerticalNonTyping envM)
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e : UInt32} (heV : S.f3.arena.exprValid e)
    (htagGe2 : 2 ≤ (m.read32 (exprAddr e)).toNat)
    (hKey0 : m.read32 (inferCacheSlotAddr e) = e)
    (hKey1 : m.read32 (inferCacheSlotAddr e + 4) = 0)
    (hEp : cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true)
    (hFlag : ¬(toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0) ∨ g 41 ≠ 0)
    (htyNe0 : m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF ≠ 0)
    (htySound : let ty := m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF
      S.f3.arena.exprValid ty ∧ Spec.HasType env [] (S.f3.arena.denoteExpr e) (S.f3.arena.denoteExpr ty)) :
    let ty := m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF
    ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
      WasmTriple envM (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
            S1.f3.arena.exprValid ty ∧
            Spec.HasType env [] (S.f3.arena.denoteExpr e) (S1.f3.arena.denoteExpr ty))) := by
  dsimp only
  have h7 : envM FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } := hsub.get (by decide) rfl
  have h206 : envM FuncId.chk_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := hsub.get (by decide) rfl
  have h121 : envM FuncId.r2_ctx_for = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_ctx_for } := hsub.get (by decide) rfl
  have h230 : envM FuncId.chk_infer_cache_get = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_infer_cache_get } := hsub.get (by decide) rfl
  obtain ⟨litNatB, litStrB, projB, hdec⟩ := decode_infer_type_f3
  refine ⟨_, hdec, ?_⟩
  rintro _ rfl; unfold inferTypePrefix FuncPost; simp only [List.cons_append, List.nil_append]
  have heNe0 : e ≠ 0 := S.f3.arena.expr_valid_ne0 e heV
  apply wp_localGet; wasm_norm; apply wp_i32Eqz
  apply wp_ifElse_false (by rw [beq_false_of_ne heNe0]; rfl); apply wp_nil
  apply wp_i32Const
  refine wp_call h7 decode_stat_inc (by rfl) (stat_inc_low_triple 36 (by decide) S.f3.arena.mem_size _ rfl) ?_
  rintro st1 ⟨_, hg1, hsz1, hag1⟩; refine ⟨[], by simp [takeResults], ?_⟩; rw [hg1]
  obtain ⟨B1, S1, hMono1⟩ := completeState_of_stat_write S B hsz1 hag1
  have heV1 : S1.f3.arena.exprValid e := (hMono1.1 e heV).1
  have htag1 : st1.mem.read32 (exprAddr e + 0) = m.read32 (exprAddr e) := by
    have hlt := S.f3.arena.expr_valid_lt e heV; have hea := exprAddr_toNat e hlt; have hmax : exprMaxEntries = 20971519 := rfl
    simpa only [UInt32.add_zero] using (read32_eq_of_memAgreeOn hag1 (c := exprAddr e) (by omega) (by omega) (by omega)).symm
  apply wp_localGet; wasm_norm
  refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' S1.f3.arena heV1 (Or.inl ⟨rfl, rfl⟩) _ rfl) ?_
  rintro st2 ⟨hstk2, hg2, hm2⟩; refine ⟨[st1.mem.read32 (exprAddr e + 0)], by simp [hstk2, takeResults], ?_⟩
  rw [hg2, hm2, htag1]
  apply wp_localSet; apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32LeU
  have hleF : (boolToU32 (m.read32 (exprAddr e) ≤ 1) != 0) = false := by
    have hnot : ¬(m.read32 (exprAddr e) ≤ 1) := by rw [UInt32.le_iff_toNat_le]; have : (1 : UInt32).toNat = 1 := rfl; omega
    simp [hnot, boolToU32]
  apply wp_ifElse_false hleF; apply wp_nil
  apply wp_localGet; wasm_norm
  refine wp_call h121 decode_r2_ctx_for (by rfl) (r2_ctx_for_empty_triple e B1.lctxEmpty _ rfl) ?_
  rintro st3 ⟨hstk3, hg3, hm3⟩; refine ⟨[0], by simp [hstk3, takeResults], ?_⟩; rw [hg3, hm3]
  apply wp_localSet; apply wp_localGet; apply wp_localGet; wasm_norm
  obtain ⟨hcaLo, hcaHi⟩ := inferCacheSlotAddr_bounds e
  have hce : ∀ off : UInt32, off.toNat ≤ 12 → st1.mem.read32 (inferCacheSlotAddr e + off) = m.read32 (inferCacheSlotAddr e + off) := fun off hoff =>
    (read32_eq_of_memAgreeOn hag1 (c := inferCacheSlotAddr e + off)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
  have hce0 : st1.mem.read32 (inferCacheSlotAddr e) = e := by simpa using (hce 0 (by decide)).trans (by simpa using hKey0)
  have hce4 : st1.mem.read32 (inferCacheSlotAddr e + 4) = 0 := (hce 4 (by decide)).trans hKey1
  have hce8 : st1.mem.read32 (inferCacheSlotAddr e + 8) = m.read32 (inferCacheSlotAddr e + 8) := hce 8 (by decide)
  have hce12 : st1.mem.read32 (inferCacheSlotAddr e + 12) = m.read32 (inferCacheSlotAddr e + 12) := hce 12 (by decide)
  refine wp_call h230 decode_chk_infer_cache_get (by rfl)
    (chk_infer_cache_get_hit_triple hsub S1.f3.arena.mem_size hce0 hce4 (by rw [hce12]; exact hEp) (by rw [hce8]; exact hFlag) _ rfl) ?_
  rintro st4 ⟨hstk4, hg4, hm4⟩; rw [hce8] at hstk4
  refine ⟨[m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF], by simp [hstk4, takeResults], ?_⟩; rw [hg4, hm4]
  apply wp_localSet; apply wp_localGet; wasm_norm
  apply wp_ifElse_true (by simp [bne_iff_ne, htyNe0])
  apply wp_i32Const
  refine wp_call h7 decode_stat_inc (by rfl) (stat_inc_low_triple 40 (by decide) S1.f3.arena.mem_size _ rfl) ?_
  rintro st5 ⟨_, hg5, hsz5, hag5⟩; refine ⟨[], by simp [takeResults], ?_⟩; rw [hg5]
  obtain ⟨B2, S2, hMono2⟩ := completeState_of_stat_write S1 B1 hsz5 hag5
  apply wp_localGet; wasm_norm; apply wp_ret
  have hMono := hMono1.trans hMono2; obtain ⟨htyV2, htyD2⟩ := hMono.1 _ htySound.1
  exact ⟨Or.inr trivial, rfl, B2, S2, hMono, htyV2, by rw [htyD2]; exact htySound.2⟩

/-- Direct instantiation of `inferTypeComplete_cache_hit_mono` on real `Generated.All.allKernelEnv`. -/
theorem inferTypeComplete_cache_hit_mono_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e : UInt32} (heV : S.f3.arena.exprValid e) (htagGe2 : 2 ≤ (m.read32 (exprAddr e)).toNat)
    (hKey0 : m.read32 (inferCacheSlotAddr e) = e) (hKey1 : m.read32 (inferCacheSlotAddr e + 4) = 0)
    (hEp : cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true)
    (hFlag : ¬(toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0) ∨ g 41 ≠ 0)
    (htyNe0 : m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF ≠ 0)
    (htySound : let ty := m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF
      S.f3.arena.exprValid ty ∧ Spec.HasType env [] (S.f3.arena.denoteExpr e) (S.f3.arena.denoteExpr ty)) :
    let ty := m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF
    ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
            S1.f3.arena.exprValid ty ∧ Spec.HasType env [] (S.f3.arena.denoteExpr e) (S1.f3.arena.denoteExpr ty))) :=
  inferTypeComplete_cache_hit_mono subVertical_allKernelEnv S B heV htagGe2 hKey0 hKey1 hEp hFlag htyNe0 htySound

-- =============================================================================
-- 4. Direct `allKernelEnv` Instantiations (Zero Axioms)
-- =============================================================================

/-- Direct instantiation of `verifyPairComplete_nonlam_mono` on real `Generated.All.allKernelEnv`. -/
theorem verifyPairComplete_nonlam_mono_allKernelEnv
    {m g env l1 e1 l2 e2 dRem} (S : CompleteState m g env) {valE typeE reqProp : UInt32} {u : VLevel}
    (hvV : S.f3.arena.exprValid valE) (htV : S.f3.arena.exprValid typeE)
    (hNotPair : m.read32 (exprAddr valE) ≠ 5 ∨ m.read32 (exprAddr typeE) ≠ 6)
    (hReqProp : reqProp = 0 ∨ (reqProp = 1 ∧ u = .zero))
    (hSortAndCheck : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [typeE], g, m, []⟩) chkInferSortInstrs
        (FuncPost (fun st1 => ∃ lvl : UInt32, st1.stack = [lvl] ∧ ¬(toInt32 lvl < 0) ∧
          ArenaBudget st1.mem st1.globals l1 e1 dRem ∧
          ∃ S1 : CompleteState st1.mem st1.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
            S1.f3.arena.lvlValid lvl ∧ S1.f3.arena.denoteLevel lvl = u ∧
            ∃ bodyC : FuncBody, Decode.decodeBody rawBody_chk_check_type = some bodyC ∧
              WasmTriple allKernelEnv (fun st => st = ⟨initLocals [valE, typeE], st1.globals, st1.mem, []⟩) bodyC.instrs
                (FuncPost (fun st2 => st2.stack = [1] ∧ ArenaBudget st2.mem st2.globals l2 e2 dRem ∧
                  ∃ S2 : CompleteState st2.mem st2.globals env, ArenaMono S1.f3.arena S2.f3.arena))))) :
    ∃ body : FuncBody, Decode.decodeBody rawBody_chk_verify_decl_pair = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [valE, typeE, reqProp], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena)) :=
  verifyPairComplete_nonlam_mono subVertical_allKernelEnv S hvV htV hNotPair hReqProp hSortAndCheck

/-- **Flagship Wave 25 `allKernelEnv` Monotone Completeness Theorem**:
    Instantiates `kernel_init_completeness_mono` directly on real `Generated.All.allKernelEnv`
    using `subVertical_allKernelEnv` (zero axioms, monotone `ArenaMono` + `ArenaBudget`). -/
theorem kernel_init_completeness_mono_allKernelEnv
    {lStep eStep : Nat} (htc : TypingCompletenessContractsMono allKernelEnv lStep eStep)
    (ds : List VDecl) (hCoreAll : ∀ d ∈ ds, CoreDttDecl d) (hValidEnv : Spec.ValidEnv ds.reverse)
    (hLvlBnd : declsLvlNeed ds + ds.length * (2 * lStep) ≤ 32766)
    (hExprBnd : declsExprNeed ds + ds.length * (2 * eStep) ≤ 196606) (hDeclBnd : ds.length ≤ 32766) :
    ∃ m' g', ExecComplete allKernelEnv postInitMem postInitGlobals [] ds m' g' ds.reverse ∧
      Nonempty (F3KernelState m' g' ds.reverse) :=
  kernel_init_completeness_mono subVertical_allKernelEnv htc ds hCoreAll hValidEnv hLvlBnd hExprBnd hDeclBnd

end Proofs.Completeness
