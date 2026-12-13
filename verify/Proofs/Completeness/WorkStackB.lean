import Proofs.Completeness.PolyConstComplete
import Proofs.InferAppBinder.BinderOps
import Generated.Decoded.InferLet

/-!
  `Proofs.Completeness.WorkStackB` — Shared Work Stack B (`[0x3B000000, 0x3C000000)`, global 10)
  Preservation & Field-Reader Helpers for `$chk_infer_let`, `$chk_infer_app`, and `$chk_infer_binder`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid

/-- Work Stack B writes (`[0x3B000000, 0x3C000000)`) and `g 10` updates preserve `ArenaBudget`. -/
theorem arenaBudget_of_workStackB_mod {m m' : ByteMem} {g g' : Nat → UInt32} {l e d : Nat}
    (B : ArenaBudget m g l e d) (hsz : m'.sizeBytes = m.sizeBytes)
    (hg : ∀ k, k ≠ 10 → g' k = g k)
    (hmem : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → m'.read8 x = m.read8 x) :
    ArenaBudget m' g' l e d := by
  have hagLo : memAgreeOn m m' 0x2C 0x3B000000 := fun x _ h2 => (hmem x (Or.inl h2)).symm
  have h60 : m'.read32 60 = m.read32 60 :=
    (read32_eq_of_memAgreeOn hagLo (c := 60) (by decide) (by decide) (by decide)).symm
  exact {
    memSize := by rw [hsz]; exact B.memSize
    lvlCap := by rw [hg 2 (by decide)]; exact B.lvlCap
    lvlNoRehash := by rw [hg 2 (by decide), hg 18 (by decide)]; exact B.lvlNoRehash
    lvlMaskLe := by rw [hg 18 (by decide)]; exact B.lvlMaskLe
    exprCap := by rw [hg 3 (by decide)]; exact B.exprCap
    exprNoRehash := by rw [hg 3 (by decide), hg 19 (by decide)]; exact B.exprNoRehash
    exprMaskLe := by rw [hg 19 (by decide)]; exact B.exprMaskLe
    declCap := by rw [hg 5 (by decide)]; exact B.declCap
    declNoGrow := by rw [hg 5 (by decide), hg 40 (by decide)]; exact B.declNoGrow
    envMaskLe := by rw [hg 40 (by decide)]; exact B.envMaskLe
    persistent := by rw [hg 13 (by decide)]; exact B.persistent
    lctxEmpty := by rw [hg 6 (by decide)]; exact B.lctxEmpty
    clean60 := by rw [h60]; exact B.clean60
    g5Pos := by rw [hg 5 (by decide)]; exact B.g5Pos
    gInit := by rw [hg 5 (by decide), hg 40 (by decide)]; exact B.gInit
  }

/-- Work Stack B writes (`[0x3B000000, 0x3C000000)`) and `g 10` updates preserve
    `CompleteState` and `ArenaMono`. -/
theorem completeState_of_workStackB_mod {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    {l e d : Nat} (S : CompleteState m g env) (B : ArenaBudget m g l e d)
    (hsz : m'.sizeBytes = m.sizeBytes) (hg : ∀ k, k ≠ 10 → g' k = g k)
    (hmem : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → m'.read8 x = m.read8 x) :
    ∃ S' : CompleteState m' g' env, ArenaMono S.f3.arena S'.f3.arena := by
  have hagLo : memAgreeOn m m' 0x2C 0x3B000000 := fun x _ h2 => (hmem x (Or.inl h2)).symm
  have h60 : m'.read32 60 = m.read32 60 :=
    (read32_eq_of_memAgreeOn hagLo (c := 60) (by decide) (by decide) (by decide)).symm
  let A' : ArenaValid m' g' env [] :=
    Proofs.InferAppBinder.ArenaValid.of_workStackB_mod S.f3.arena hsz hg hmem
  have hrExpr : ∀ e off : UInt32, S.f3.arena.exprValid e → off.toNat ≤ 28 →
      m'.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := by
    intro e off he hoff; have hlt := S.f3.arena.expr_valid_lt e he; have hea := exprAddr_toNat e hlt
    have hmax : exprMaxEntries = 20971519 := rfl
    exact (read32_eq_of_memAgreeOn hagLo (c := exprAddr e + off)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
  have hrEnv : ∀ sl : UInt32, sl.toNat ≤ (g 40).toNat → m'.read32 (envHtAddr sl) = m.read32 (envHtAddr sl) := by
    intro sl hsl; have hml := B.envMaskLe; have ha := envHtAddr_toNat sl (by omega)
    exact (read32_eq_of_memAgreeOn hagLo (c := envHtAddr sl) (by omega) (by omega) (by omega)).symm
  have hrDecl : ∀ did off : UInt32, did.toNat < declMaxEntries → off.toNat ≤ 16 →
      m'.read32 (declAddr did + off) = m.read32 (declAddr did + off) := by
    intro did off hd hoff; have hda := declAddr_toNat did hd; have hdm : declMaxEntries = 524287 := rfl
    exact (read32_eq_of_memAgreeOn hagLo (c := declAddr did + off)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
  let hF3' : F3KernelState m' g' env := {
    arena := A'
    validEnv := S.f3.validEnv
    hgInit := by rw [hg 5 (by decide), hg 40 (by decide)]; exact S.f3.hgInit
    hclean60 := by rw [h60]; exact S.f3.hclean60
    hdidLtCnt := fun sl hsl => by
      rw [hg 40 (by decide)] at hsl; rw [hg 5 (by decide), hrEnv sl hsl]; exact S.f3.hdidLtCnt sl hsl
    hAuxDisjExpr := fun e he n ls hde => by
      rw [hrExpr e 8 he (by decide), hrExpr e 12 he (by decide)]; exact S.f3.hAuxDisjExpr e he n ls hde
    hAuxDisjDecl := fun sl hsl => by
      dsimp only at hsl ⊢; rw [hg 40 (by decide)] at hsl; rw [hrEnv sl hsl]; intro hne
      have hlt := (S.f3.arena.env_ht_sound sl hsl hne).1
      rw [hrDecl _ 8 hlt (by decide), hrDecl _ 12 hlt (by decide)]; exact S.f3.hAuxDisjDecl sl hsl hne
  }
  let hS' : CompleteState m' g' env := {
    f3 := hF3'
    hfmaxAll := fun e he => by unfold FmaxBitInv; rw [hrExpr e 28 he (by decide)]; exact S.hfmaxAll e he
    hidNe0 := by rw [hg 3 (by decide)]; exact S.hidNe0
    hidLt := by rw [hg 3 (by decide)]; exact S.hidLt
    hfresh := fun e he => by rw [hg 3 (by decide)]; exact S.hfresh e he
    hg18Pow2 := by rw [hg 18 (by decide)]; exact S.hg18Pow2
    hg40Pow2 := by rw [hg 40 (by decide)]; exact S.hg40Pow2
    hlvlOcc := by
      rw [hg 18 (by decide), hg 2 (by decide)]
      have heq : lvlHtOccupied m' (g 18) = lvlHtOccupied m (g 18) := by
        unfold lvlHtOccupied; apply List.countP_congr; intro i hi; rw [List.mem_range] at hi
        have hml := B.lvlMaskLe; have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        have ha := lvlHtAddr_toNat (UInt32.ofNat i) (by omega)
        rw [(read32_eq_of_memAgreeOn hagLo (c := lvlHtAddr (UInt32.ofNat i)) (by omega) (by omega) (by omega)).symm]
      rw [heq]; exact S.hlvlOcc
    henvOcc := by
      rw [hg 40 (by decide), hg 5 (by decide)]
      have heq : envHtOccupied m' (g 40) = envHtOccupied m (g 40) := by
        unfold envHtOccupied; apply List.countP_congr; intro i hi; rw [List.mem_range] at hi
        have hml := B.envMaskLe; have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        rw [hrEnv (UInt32.ofNat i) (by omega)]
      rw [heq]; exact S.henvOcc
    hSortL1Fresh := fun id hid1 hid2 => by
      rw [hg 2 (by decide)] at hid1; rw [hg 14 (by decide)]
      have ha := sortL1Addr_toNat id hid2
      rw [(read32_eq_of_memAgreeOn hagLo (c := sortL1Addr id) (by omega) (by omega) (by omega)).symm]
      exact S.hSortL1Fresh id hid1 hid2
    hInferFresh := fun id hid s hs => by
      rw [hg 3 (by decide)] at hid
      have hca : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
        rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
        have h4 : (4 : UInt32).toNat % 32 = 4 := (by decide); have h36 : (0x36000000 : UInt32).toNat = 0x36000000 := (by decide)
        rw [h4, h36, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
      have h12 : ((0x36000000 : UInt32) + (s <<< 4) + 12).toNat = 0x36000000 + s.toNat * 16 + 12 := by
        rw [UInt32.toNat_add, hca]; have : (12 : UInt32).toNat = 12 := rfl; omega
      have hep : cacheEpochValid g' (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) =
          cacheEpochValid g (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) := by
        unfold cacheEpochValid; rw [hg 11 (by decide), hg 12 (by decide)]
      dsimp only
      rw [(read32_eq_of_memAgreeOn hagLo (c := (0x36000000 : UInt32) + (s <<< 4)) (by omega) (by omega) (by omega)).symm,
          (read32_eq_of_memAgreeOn hagLo (c := (0x36000000 : UInt32) + (s <<< 4) + 12) (by omega) (by omega) (by omega)).symm, hep]
      exact S.hInferFresh id hid s hs
    hConstLo := fun e he n ls hde => by
      dsimp only; rw [hrExpr e 8 he (by decide), hrExpr e 12 he (by decide), hg 3 (by decide), hg 2 (by decide)]
      rcases S.hConstLo e he n ls hde with h0 | ⟨hlo, hhi, hltL⟩
      · exact Or.inl h0
      · refine Or.inr ⟨hlo, hhi, fun l hl => ?_⟩
        have he3 := exprAddr_toNat (g 3) S.hidLt; have hidLtN : (g 3).toNat < 20971519 := S.hidLt
        rw [← readU32ListFrom_eq_of_memAgreeOn hagLo 0 _ (by omega) (by omega) (by omega)] at hl; exact hltL l hl
    hDeclLo := fun sl hsl => by
      rw [hg 40 (by decide)] at hsl; rw [hg 3 (by decide)]
      dsimp only; rw [hrEnv sl hsl]; intro hne; have hlt := (S.f3.arena.env_ht_sound sl hsl hne).1
      rw [hrDecl _ 8 hlt (by decide), hrDecl _ 12 hlt (by decide)]; exact S.hDeclLo sl hsl hne
  }
  exact ⟨hS', ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩⟩

/-- General expression field reader triple for any offset `off ≤ 28` (including `loose_bvar = 24`, `flags = 28`). -/
theorem chk_expr_field28_triple {envM : ModuleEnv} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx) {e : UInt32}
    (heV : A.exprValid e) {base : UInt32} (off : UInt32)
    (hbase : base = (0x06800000 : UInt32) + off ∧ off.toNat ≤ 28) :
    WasmTriple envM (fun st => st = ⟨initLocals [e], g, m, []⟩)
      (exprFieldInstrs base)
      (FuncPost (fun st' => st'.stack = [m.read32 (exprAddr e + off)] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold exprFieldInstrs FuncPost; have hlt := A.expr_valid_lt e heV; have hea := exprAddr_toNat e hlt
  have hmax : exprMaxEntries = 20971519 := rfl; have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hsz := A.mem_size; have h5s : (5 : UInt32) &&& 31 = 5 := by decide
  have hsh : (e <<< (5 &&& 31)).toNat = e.toNat * 32 := by
    rw [h5s, UInt32.toNat_shiftLeft]; have h5m : (5 : UInt32).toNat % 32 = 5 := by decide
    rw [h5m, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
  have hbN : base.toNat = 0x06800000 + off.toNat := by
    rw [hbase.1, UInt32.toNat_add]; have : (0x06800000 : UInt32).toNat = 0x06800000 := rfl; omega
  have hEqA : base + (e <<< (5 &&& 31)) = exprAddr e + off := by
    apply u32_eq_of_toNat; rw [UInt32.toNat_add, UInt32.toNat_add, hsh, hbN, hea]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; wasm_norm
  rw [hEqA]; apply wp_i32Load0 (by rw [UInt32.toNat_add, hea, Nat.mod_eq_of_lt (by omega)]; omega); apply wp_nil
  exact ⟨Or.inl rfl, rfl, rfl, rfl⟩

/-- Real-bytecode `$chk_inst_if_loose` (`func 236`) at `n = 0`: returns `e` immediately
    without touching globals or memory. -/
theorem chk_inst_if_loose_zero_triple {envM : ModuleEnv} (hsub : SubVerticalNonTyping envM)
    {m g env lctx} (A : ArenaValid m g env lctx) {e sp : UInt32} (heV : A.exprValid e) :
    WasmTriple envM (fun st => st = ⟨initLocals [e, sp, 0], g, m, []⟩) body_chk_inst_if_loose.instrs
      (FuncPost (fun st' => st'.stack = [e] ∧ st'.globals = g ∧ st'.mem = m)) := by
  have h211 : envM FuncId.chk_expr_loose_bvar = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_loose_bvar } :=
    hsub.get (by decide) rfl
  rintro _ rfl; unfold body_chk_inst_if_loose FuncPost; dsimp only
  apply wp_localGet; apply wp_i32Const; apply wp_i32Ne
  apply wp_localGet; wasm_norm
  refine wp_call h211 decode_chk_expr_loose_bvar (by rfl)
    (chk_expr_field28_triple A heV 24 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩; refine ⟨[m.read32 (exprAddr e + 24)], by simp [hstk1, takeResults], ?_⟩
  rw [hg1, hm1]
  apply wp_i32Const; apply wp_i32Ne; apply wp_i32And
  apply wp_ifElse_false (by simp [boolToU32]); apply wp_nil
  apply wp_localGet; apply wp_nil; wasm_norm
  exact ⟨Or.inl trivial, by simp, trivial, trivial⟩

end Proofs.Completeness
