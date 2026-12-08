import Proofs.VerticalF3Split.KernelInit
import Proofs.ArenaAlloc

/-!
  `Proofs.KernelWitness.State` — Inductive Kernel State Invariant (`KernelExecState`)
  Across Real Wasm32 Level/Expression Allocations and `$chk_add_decl` Acceptance.

  Extends `VerticalSoundnessF3.F3KernelState` with the arena-allocation readiness
  fields (`hfmaxAll`, `hidNe0`, `hidLt`, `hfresh`, `hg13`, `hg19`) so that both
  `Proofs.ArenaAlloc` (`$level_mk_succ`, `$expr_mk_*`, `$expr_intern`) and
  `$chk_add_decl` preserve the exact same inductive state invariant starting from
  `Proofs.InitValid.postKernelInit_arenaValid`.
-/

namespace Proofs.KernelWitness

open Wasm Wasm.Hoare Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.InitValid Proofs.ArenaAlloc

/--
  Tracks that `A : ArenaValid m g env []` matches the exact concrete level table
  `lvls` (index `0..lvls.length-1`) and expression table `exprs` (index `1..exprs.length`)
  allocated along a trace starting from `postKernelInit` (`lvls = [.zero]`, `exprs = []`).
-/
structure ArenaMatchesTrace {m g env} (lvls : List VLevel) (exprs : List VExpr)
    (A : ArenaValid m g env []) : Prop where
  hLvlLen  : (g 2).toNat = lvls.length
  hLvlV    : ∀ l : UInt32, A.lvlValid l ↔ l.toNat < lvls.length
  hLvlD    : ∀ l : UInt32, (h : l.toNat < lvls.length) → A.denoteLevel l = lvls[l.toNat]
  hExprLen : (g 3).toNat = exprs.length + 1
  hExprV   : ∀ e : UInt32, A.exprValid e ↔ 0 < e.toNat ∧ e.toNat ≤ exprs.length
  hExprD   : ∀ e : UInt32, (h : 0 < e.toNat ∧ e.toNat ≤ exprs.length) →
               A.denoteExpr e = exprs[e.toNat - 1]'(by omega)

/--
  Full inductive invariant of the Wasm32 kernel state across arbitrary interleaved
  real Wasm32 level allocations, expression allocations, and declaration acceptances.
-/
structure KernelExecState (m : ByteMem) (g : Nat → UInt32) (env : VEnv)
    (lvls : List VLevel) (exprs : List VExpr) where
  f3         : F3KernelState m g env
  hMatch     : ArenaMatchesTrace lvls exprs f3.arena
  hfmaxAll   : ∀ e, f3.arena.exprValid e → FmaxBitInv m e
  hidNe0     : g 3 ≠ 0
  hidLt      : (g 3).toNat < exprMaxEntries
  hfresh     : ∀ e, f3.arena.exprValid e → e.toNat < (g 3).toNat
  hg13       : g 13 = 2147483647
  hg19       : (g 19).toNat ≤ 16777215
  hInferZero : env = [] → ∀ x : UInt32, 0x36000000 ≤ x.toNat ∧ x.toNat < 0x36040000 → m.read8 x = 0

/-- Build `ExprAllocReady S.f3.arena` from `KernelExecState` plus infer-cache freshness. -/
theorem KernelExecState.toAllocReady {m g env lvls exprs} (S : KernelExecState m g env lvls exprs)
    (hInferFresh : ∀ s : UInt32, s.toNat < 16384 →
      let caddr := (0x36000000 : UInt32) + (s <<< 4)
      cacheEpochValid g (m.read32 (caddr + 12)) = true →
      m.read32 caddr ≠ g 3)
    (hConstLo : ∀ e, S.f3.arena.exprValid e → ∀ n ls, S.f3.arena.denoteExpr e = .const n ls →
      let cLen := m.read32 (exprAddr e + 12)
      let bOff := m.read32 (exprAddr e + 8)
      cLen = 0 ∨ (0x2C ≤ bOff.toNat ∧ bOff.toNat + cLen.toNat * 4 ≤ (exprAddr (g 3)).toNat))
    (hDeclLo : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did := m.read32 (envHtAddr slot)
      did ≠ 0 →
        let daddr := declAddr did
        let off := m.read32 (daddr + 8)
        let len := (m.read32 (daddr + 12)).toNat
        len = 0 ∨ (0x2C ≤ off.toNat ∧ off.toNat + len * 4 ≤ (exprAddr (g 3)).toNat)) :
    ExprAllocReady S.f3.arena where
  hfmaxAll    := S.hfmaxAll
  hidNe0      := S.hidNe0
  hidLt       := S.hidLt
  hfresh      := S.hfresh
  hconstList  := hConstLo
  hdeclList   := hDeclLo
  hInferFresh := hInferFresh

/--
  Establishes `KernelExecState m_init postInitGlobals [] [.zero] []` directly from
  `VerticalSoundnessF3.postKernelInit_f3State_empty` (`I0`).
-/
theorem postKernelInit_kernelExecState :
    ∃ m1 m2 m_init : ByteMem,
      initMem.store32 0x0200000C 0x811C9DC5 = some m1 ∧
      m1.store32 0x0500000C 0x9E3779B9 = some m2 ∧
      byteExecRaw kernelEnv 100 Generated.rawBody_write_canaries [] postInitGlobals m2 =
        some ([], postInitGlobals, m_init) ∧
      byteExecRaw kernelEnv 130 Generated.rawBody_check_canaries [] postInitGlobals m_init =
        some ([1], postInitGlobals, m_init) ∧
      Nonempty (KernelExecState m_init postInitGlobals [] [.zero] []) := by
  obtain ⟨m1, m2, m_init, hm1, hm2, hwc, hcc, S0, hEmptyExpr, hLvlZero⟩ := postKernelInit_f3State_empty
  refine ⟨m1, m2, m_init, hm1, hm2, hwc, hcc, ⟨{
    f3       := S0
    hMatch   := {
      hLvlLen  := rfl
      hLvlV    := fun l => by
        rw [hLvlZero l]; constructor
        · intro h; subst h; decide
        · intro h; have h0n : (0 : UInt32).toNat = 0 := rfl; exact u32_eq_of_toNat (by simp at h; omega)
      hLvlD    := fun l h => by
        have h0n : (0 : UInt32).toNat = 0 := rfl
        have hl0 : l = 0 := u32_eq_of_toNat (by simp at h; omega)
        subst hl0; exact S0.arena.lvl_zero_eq
      hExprLen := rfl
      hExprV   := fun e => ⟨fun h => absurd h (hEmptyExpr e), fun ⟨h1, h2⟩ => by simp at h2; omega⟩
      hExprD   := fun _ ⟨h1, h2⟩ => by simp at h2; omega
    }
    hfmaxAll   := fun e he => absurd he (hEmptyExpr e)
    hidNe0     := by decide
    hidLt      := by decide
    hfresh     := fun e he => absurd he (hEmptyExpr e)
    hg13       := rfl
    hg19       := by decide
    hInferZero := fun _ x hx => by
      have hcanRange : ∀ lo hi : Nat,
          Kernel.canaryAddrs.all (fun c => decide (c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ lo ∨ hi ≤ c.toNat))) = true →
          ∀ c ∈ Kernel.canaryAddrs, c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ lo ∨ hi ≤ c.toNat) := by
        intro lo hi hall c hc; rw [List.all_eq_true] at hall; exact of_decide_eq_true (hall c hc)
      have hm1sz : m1.sizeBytes = Kernel.memSizeBytes := by
        unfold ByteMem.store32 at hm1; split at hm1
        · simpa [initMem] using congrArg ByteMem.sizeBytes (Option.some.inj hm1).symm
        · cases hm1
      have hm2sz : m2.sizeBytes = Kernel.memSizeBytes := by
        unfold ByteMem.store32 at hm2; split at hm2
        · simpa [hm1sz] using congrArg ByteMem.sizeBytes (Option.some.inj hm2).symm
        · cases hm2
      obtain ⟨hwcSpec, _⟩ := Proofs.MemorySafety.write_canaries_spec postInitGlobals m2 (by rw [hm2sz]; exact Nat.le_refl _)
      have hmfEq : m_init = Proofs.MemorySafety.writeCanariesMem Kernel.canaryAddrs m2 :=
        (Prod.mk.inj (Prod.mk.inj (Option.some.inj (hwc.symm.trans hwcSpec))).2).2
      have hcanDisj : ∀ (addrs : List UInt32) (mem : ByteMem),
          (∀ c ∈ addrs, c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ x.toNat ∨ x.toNat < c.toNat)) →
          (Proofs.MemorySafety.writeCanariesMem addrs mem).read8 x = mem.read8 x := by
        intro addrs
        induction addrs with
        | nil => intro _ _; rfl
        | cons c rest ih =>
          intro mem hd
          have hc := hd c List.mem_cons_self
          rw [Proofs.MemorySafety.writeCanariesMem, List.foldl_cons]
          have hstep := ih (Kernel.write32 mem c Kernel.canaryMagic) (fun c' hc' => hd c' (List.mem_cons_of_mem c hc'))
          change (Proofs.MemorySafety.writeCanariesMem rest (Kernel.write32 mem c Kernel.canaryMagic)).read8 x = mem.read8 x
          rw [hstep]; unfold Kernel.write32
          have hne0 : (x == c) = false := beq_false_of_ne (fun h => by subst h; omega)
          have hne1 : (x == c + 1) = false := beq_false_of_ne (fun h => by
            have : (c + 1).toNat = c.toNat + 1 := by rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
            have := congrArg UInt32.toNat h; omega)
          have hne2 : (x == c + 2) = false := beq_false_of_ne (fun h => by
            have : (c + 2).toNat = c.toNat + 2 := by rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; omega
            have := congrArg UInt32.toNat h; omega)
          have hne3 : (x == c + 3) = false := beq_false_of_ne (fun h => by
            have : (c + 3).toNat = c.toNat + 3 := by rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; omega
            have := congrArg UInt32.toNat h; omega)
          simp [hne0, hne1, hne2, hne3]
      rw [hmfEq, hcanDisj Kernel.canaryAddrs m2 (fun c hc => by
        have ⟨h1, h2⟩ := hcanRange 0x36000000 0x36040000 (by decide) c hc; exact ⟨h1, by omega⟩)]
      have r2 := ByteMem.read8_store32_disjoint (a := x) hm2 (by decide) (by
        have h05 : (0x0500000C : UInt32).toNat = 0x0500000C := by decide
        omega)
      have r1 := ByteMem.read8_store32_disjoint (a := x) hm1 (by decide) (by
        have h02 : (0x0200000C : UInt32).toNat = 0x0200000C := by decide
        omega)
      rw [r2, r1]; rfl
  }⟩⟩

/--
  Generic preservation of `KernelExecState` across any expression-allocation step
  whose memory writes lie inside `ExprAllocModRegion (g 3)` and which increments `g 3`.
-/
theorem kernelExecState_of_exprAlloc
    {m m' : ByteMem} {g : Nat → UInt32} {env : VEnv} {lvls : List VLevel} {exprs : List VExpr}
    (S : KernelExecState m g env lvls exprs)
    {newExpr : VExpr}
    (hnextLt : (g 3 + 1).toNat < exprMaxEntries)
    (hmod : Modifies (ExprAllocModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), m', []⟩)
    (A' : ArenaValid m' (setAt g 3 (g 3 + 1)) env [])
    (hLvlV' : A'.lvlValid = S.f3.arena.lvlValid)
    (hLvlD' : A'.denoteLevel = S.f3.arena.denoteLevel)
    (_hnewV : A'.exprValid (g 3))
    (hnewD : A'.denoteExpr (g 3) = newExpr)
    (hvalidIff : ∀ e, A'.exprValid e ↔ S.f3.arena.exprValid e ∨ e = g 3)
    (hdenPres : ∀ e, S.f3.arena.exprValid e → A'.denoteExpr e = S.f3.arena.denoteExpr e)
    (hnewNotConst : ∀ n ls, newExpr ≠ .const n ls)
    (hfmax' : ∀ e, A'.exprValid e → FmaxBitInv m' e) :
    Nonempty (KernelExecState m' (setAt g 3 (g 3 + 1)) env lvls (exprs ++ [newExpr])) := by
  have hidLt := S.hidLt
  have hidAddr := exprAddr_toNat (g 3) hidLt
  have hpreId : memAgreeOn m m' 0x2C (exprAddr (g 3)).toNat :=
    memAgreeOn_of_modifies hmod (fun x hx1 hx2 hW => by
      simp only [ExprAllocModRegion] at hW; unfold exprMaxEntries at hidLt; omega)
  have hdeclAgree : memAgreeOn m m' 0x32800000 0x35000000 :=
    memAgreeOn_of_modifies hmod (fun x hx1 hx2 hW => by
      simp only [ExprAllocModRegion] at hW; unfold exprMaxEntries at hidLt; omega)
  have hg3_inc : (g 3 + 1).toNat = (g 3).toNat + 1 := by
    rw [UInt32.toNat_add]; have h1 : (1 : UInt32).toNat = 1 := rfl
    unfold exprMaxEntries at hidLt; rw [h1, Nat.mod_eq_of_lt (by omega)]
  have hclean60' : m'.read32 60 = 0 := by
    have h60n : (60 : UInt32).toNat = 60 := rfl
    have h60 := (read32_eq_of_memAgreeOn hpreId (c := 60) (by omega) (by omega) (by omega)).symm
    rw [h60, S.f3.hclean60]
  have hhtEq : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      m'.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) := by
    intro slot hs
    have hmask : (g 40).toNat ≤ 0x1FFFFF := S.f3.arena.env_mask_bound
    have ha := envHtAddr_toNat slot (by omega)
    exact (read32_eq_of_memAgreeOn hdeclAgree (by omega) (by omega) (by omega)).symm
  refine ⟨{
    f3 := {
      arena := A'
      validEnv := S.f3.validEnv
      hgInit := by simpa [setAt] using S.f3.hgInit
      hclean60 := hclean60'
      hdidLtCnt := fun slot hs => by
        simp only [setAt] at hs ⊢
        rw [hhtEq slot hs]
        exact S.f3.hdidLtCnt slot hs
      hAuxDisjExpr := fun e he n ls hde => by
        rcases (hvalidIff e).mp he with he0 | rfl
        · rw [hdenPres e he0] at hde
          have hlt := S.hfresh e he0
          have hea := exprAddr_toNat e (Nat.lt_trans hlt hidLt)
          have h8 : (exprAddr e + 8).toNat = (exprAddr e).toNat + 8 := by
            rw [UInt32.toNat_add, hea]; have : (8 : UInt32).toNat = 8 := rfl
            unfold exprMaxEntries at hidLt; exact Nat.mod_eq_of_lt (by omega)
          have h12 : (exprAddr e + 12).toNat = (exprAddr e).toNat + 12 := by
            rw [UInt32.toNat_add, hea]; have : (12 : UInt32).toNat = 12 := rfl
            unfold exprMaxEntries at hidLt; exact Nat.mod_eq_of_lt (by omega)
          have hr8 : m'.read32 (exprAddr e + 8) = m.read32 (exprAddr e + 8) :=
            (read32_eq_of_memAgreeOn hpreId (by omega) (by omega) (by unfold exprMaxEntries at hidLt; omega)).symm
          have hr12 : m'.read32 (exprAddr e + 12) = m.read32 (exprAddr e + 12) :=
            (read32_eq_of_memAgreeOn hpreId (by omega) (by omega) (by unfold exprMaxEntries at hidLt; omega)).symm
          rw [hr8, hr12]
          exact S.f3.hAuxDisjExpr e he0 n ls hde
        · rw [hnewD] at hde; exact absurd hde (hnewNotConst n ls)
      hAuxDisjDecl := fun slot hs => by
        simp only [setAt] at hs ⊢
        rw [hhtEq slot hs]
        intro hne
        have hdlt := (S.f3.arena.env_ht_sound slot hs hne).1
        have hda := declAddr_toNat (m.read32 (envHtAddr slot)) hdlt
        have h8 : (declAddr (m.read32 (envHtAddr slot)) + 8).toNat =
            (declAddr (m.read32 (envHtAddr slot))).toNat + 8 := by
          rw [UInt32.toNat_add, hda]; have : (8 : UInt32).toNat = 8 := rfl
          unfold declMaxEntries at hdlt; exact Nat.mod_eq_of_lt (by omega)
        have h12 : (declAddr (m.read32 (envHtAddr slot)) + 12).toNat =
            (declAddr (m.read32 (envHtAddr slot))).toNat + 12 := by
          rw [UInt32.toNat_add, hda]; have : (12 : UInt32).toNat = 12 := rfl
          unfold declMaxEntries at hdlt; exact Nat.mod_eq_of_lt (by omega)
        have hr8 : m'.read32 (declAddr (m.read32 (envHtAddr slot)) + 8) =
            m.read32 (declAddr (m.read32 (envHtAddr slot)) + 8) :=
          (read32_eq_of_memAgreeOn hdeclAgree (by omega) (by unfold declMaxEntries at hdlt; omega)
            (by unfold declMaxEntries at hdlt; omega)).symm
        have hr12 : m'.read32 (declAddr (m.read32 (envHtAddr slot)) + 12) =
            m.read32 (declAddr (m.read32 (envHtAddr slot)) + 12) :=
          (read32_eq_of_memAgreeOn hdeclAgree (by omega) (by unfold declMaxEntries at hdlt; omega)
            (by unfold declMaxEntries at hdlt; omega)).symm
        rw [hr8, hr12]
        exact S.f3.hAuxDisjDecl slot hs hne
    }
    hMatch := {
      hLvlLen  := by simpa [setAt] using S.hMatch.hLvlLen
      hLvlV    := by rw [hLvlV']; exact S.hMatch.hLvlV
      hLvlD    := by rw [hLvlD']; exact S.hMatch.hLvlD
      hExprLen := by
        simp only [setAt, beq_self_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
        have := S.hMatch.hExprLen; omega
      hExprV   := fun e => by
        rw [hvalidIff e, S.hMatch.hExprV e, List.length_append, List.length_singleton]
        have hlen := S.hMatch.hExprLen
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨h1, by omega⟩
          · omega
        · intro ⟨h1, h2⟩
          by_cases hlt : e.toNat ≤ exprs.length
          · exact Or.inl ⟨h1, hlt⟩
          · exact Or.inr (u32_eq_of_toNat (by omega))
      hExprD   := fun e h => by
        have hlen := S.hMatch.hExprLen
        simp only [List.length_append, List.length_singleton] at h
        by_cases hlt : e.toNat ≤ exprs.length
        · have he0 : S.f3.arena.exprValid e := (S.hMatch.hExprV e).mpr ⟨h.1, hlt⟩
          rw [hdenPres e he0, S.hMatch.hExprD e ⟨h.1, hlt⟩]
          rw [List.getElem_append_left (by omega)]
        · have heEq : e = g 3 := u32_eq_of_toNat (by omega)
          subst heEq; rw [hnewD]
          rw [List.getElem_append_right (by omega)]
          simp [show (g 3).toNat - 1 - exprs.length = 0 by omega]
    }
    hfmaxAll := hfmax'
    hidNe0   := by
      simp only [setAt, beq_self_eq_true, ↓reduceIte]
      intro h0
      have h0n : (0 : UInt32).toNat = 0 := rfl
      have := congrArg UInt32.toNat h0
      omega
    hidLt    := by simpa [setAt] using hnextLt
    hfresh   := fun e he => by
      simp only [setAt, beq_self_eq_true, ↓reduceIte]
      rcases (hvalidIff e).mp he with he0 | rfl
      · have := S.hfresh e he0; omega
      · omega
    hg13       := by simpa [setAt] using S.hg13
    hg19       := by simpa [setAt] using S.hg19
    hInferZero := fun henv x hx => by
      have hdisj := hmod.2.1 x (fun hW => by
        simp only [ExprAllocModRegion] at hW; unfold exprMaxEntries at hidLt; omega)
      rw [hdisj]; exact S.hInferZero henv x hx
  }⟩

/--
  Preservation of `KernelExecState` across `$chk_add_decl` (func 248).
-/
theorem kernelExecState_of_addDecl
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m m1 : ByteMem} {g g1 : Nat → UInt32} {env : VEnv}
    {lvls : List VLevel} {exprs : List VExpr}
    (S : KernelExecState m g env lvls exprs) {req : F3DeclReq} {d : VDecl}
    (hkind : req.kind = 1 ∨ req.kind = 2 ∨ (req.kind = 3 ∧ req.reqProp = 1))
    (hnameLt : req.name.toNat < 2097151)
    (hlpBuf : req.lpsLen.toNat = 0 ∨
      (0x2C ≤ req.lpsOff.toNat ∧ req.lpsOff.toNat + req.lpsLen.toNat * 4 ≤ 0x32800000))
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hWf :
      S.f3.arena.exprValid req.typeE ∧ FragmentF3 S.f3.arena req.typeE ∧
      (∀ ty, Spec.HasType env [] (S.f3.arena.denoteExpr req.typeE) (S.f3.arena.denoteExpr ty) →
        S.f3.arena.exprValid ty → Proofs.DeclAlloc.WhnfFastPath (S.f3.arena.denoteExpr ty)) ∧
      exprHasLpBit m req.typeE = false ∧
      (req.kind ≠ 1 →
        S.f3.arena.exprValid req.valE ∧ FragmentF3 S.f3.arena req.valE ∧ exprHasLpBit m req.valE = false ∧
        ((S.f3.arena.denoteExpr req.valE).tag ≠ 5 ∨ (S.f3.arena.denoteExpr req.typeE).tag ≠ 6)) ∧
      d = mkDeclOfKind req.kind req.name (readU32ListFrom m req.lpsOff 0 req.lpsLen.toNat)
            (S.f3.arena.denoteExpr req.typeE) (S.f3.arena.denoteExpr req.valE) req.hints)
    (hExec : byteExecRaw envM f rawBody_chk_add_decl
      [req.kind, req.name, req.lpsOff, req.lpsLen, req.typeE, req.valE, req.hints, req.reqProp]
      g m = some ([1], g1, m1)) :
    Nonempty (KernelExecState m1 g1 (d :: env) lvls exprs) := by
  obtain ⟨htV, htF3, htTyWhnf, htNoLp, hvInfo, hdEq⟩ := hWf
  have hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      m.read32 (envHtAddr slot) ≠ g 5 := by
    intro slot hs heq
    have hlt := S.f3.hdidLtCnt slot hs
    rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
  obtain ⟨_, hValidEnv, hg1, hmag, hslotPres, hdeclOther, hnewLpOff, hnewLpLen,
      A1, hA1lV, hA1lD, hA1eV, hA1eD⟩ :=
    chk_add_decl_f3_sound hext hc S.f3.arena hkind hnameLt S.f3.hgInit S.f3.hclean60
      htV htF3 htTyWhnf htNoLp hvInfo hlpBuf S.f3.hAuxDisjExpr S.f3.hAuxDisjDecl
      hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hExec
  subst hdEq
  have hg1_2 : g1 2 = g 2 := by rw [hg1]; simp [setAt]
  have hg1_3 : g1 3 = g 3 := by rw [hg1]; simp [setAt]
  have hg1_5 : g1 5 = g 5 + 1 := by rw [hg1]; simp [setAt]
  have hg1_13 : g1 13 = g 13 := by rw [hg1]; simp [setAt]
  have hg1_19 : g1 19 = g 19 := by rw [hg1]; simp [setAt]
  have hg1_40 : g1 40 = g 40 := by rw [hg1]; simp [setAt]
  have hcntLt : (g 5).toNat < (g 5 + 1).toNat := by
    have hle := S.f3.arena.decl_cnt_bound
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [UInt32.toNat_add, h1]
    unfold declMaxEntries at hle hgCntBound
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨{
    f3 := {
      arena := A1
      validEnv := hValidEnv S.f3.validEnv
      hgInit := by
        rw [hg1_5, hg1_40]
        rcases S.f3.hgInit with h1 | h2
        · exact Or.inl (by omega)
        · exact Or.inr h2
      hclean60 := by
        have h60 := (read32_eq_of_memAgreeOn hmag (c := 60) (by decide) (by decide) (by decide)).symm
        rw [h60, S.f3.hclean60]
      hdidLtCnt := fun slot hs => by
        rw [hg1_40] at hs; rw [hg1_5]
        rcases hslotPres slot hs with hsame | hnew
        · rw [hsame]; exact Nat.lt_trans (S.f3.hdidLtCnt slot hs) hcntLt
        · rw [hnew]; exact hcntLt
      hAuxDisjExpr := fun e he n ls hde => by
        rw [hA1eV] at he; rw [hA1eD] at hde
        have hlt := S.f3.arena.expr_valid_lt e he
        have hea := exprAddr_toNat e hlt
        have h8eq : (exprAddr e + 8).toNat = (exprAddr e).toNat + 8 := by
          rw [UInt32.toNat_add, hea]; have : (8 : UInt32).toNat = 8 := rfl
          unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
        have h12eq : (exprAddr e + 12).toNat = (exprAddr e).toNat + 12 := by
          rw [UInt32.toNat_add, hea]; have : (12 : UInt32).toNat = 12 := rfl
          unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
        have hr8 : m1.read32 (exprAddr e + 8) = m.read32 (exprAddr e + 8) :=
          (read32_eq_of_memAgreeOn hmag (c := exprAddr e + 8) (by omega)
            (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
        have hr12 : m1.read32 (exprAddr e + 12) = m.read32 (exprAddr e + 12) :=
          (read32_eq_of_memAgreeOn hmag (c := exprAddr e + 12) (by omega)
            (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
        rw [hr8, hr12]; exact S.f3.hAuxDisjExpr e he n ls hde
      hAuxDisjDecl := fun slot hs => by
        rw [hg1_40] at hs; dsimp only
        rcases hslotPres slot hs with hsame | hnew
        · rw [hsame]; intro hne
          have hdlt := (S.f3.arena.env_ht_sound slot hs hne).1
          have hneG5 : m.read32 (envHtAddr slot) ≠ g 5 := hdidFreshSlot slot hs
          rw [hdeclOther _ hdlt hneG5 8 (by decide), hdeclOther _ hdlt hneG5 12 (by decide)]
          exact S.f3.hAuxDisjDecl slot hs hne
        · rw [hnew]; intro _
          rw [hnewLpOff, hnewLpLen]
          rcases hlpBuf with h0 | ⟨_, hhi⟩
          · exact Or.inl h0
          · exact Or.inr hhi
    }
    hMatch := {
      hLvlLen  := by rw [hg1_2]; exact S.hMatch.hLvlLen
      hLvlV    := by rw [hA1lV]; exact S.hMatch.hLvlV
      hLvlD    := by rw [hA1lD]; exact S.hMatch.hLvlD
      hExprLen := by rw [hg1_3]; exact S.hMatch.hExprLen
      hExprV   := by rw [hA1eV]; exact S.hMatch.hExprV
      hExprD   := by rw [hA1eD]; exact S.hMatch.hExprD
    }
    hfmaxAll := fun e he => by
      rw [hA1eV] at he
      have hlt := S.f3.arena.expr_valid_lt e he
      have hea := exprAddr_toNat e hlt
      have h28 : (exprAddr e + 28).toNat = (exprAddr e).toNat + 28 := by
        rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl
        unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
      have hr28 : m1.read32 (exprAddr e + 28) = m.read32 (exprAddr e + 28) :=
        (read32_eq_of_memAgreeOn hmag (c := exprAddr e + 28) (by omega)
          (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
      unfold FmaxBitInv; rw [hr28]; exact S.hfmaxAll e he
    hidNe0 := by rw [hg1_3]; exact S.hidNe0
    hidLt  := by rw [hg1_3]; exact S.hidLt
    hfresh := fun e he => by rw [hA1eV] at he; rw [hg1_3]; exact S.hfresh e he
    hg13       := by rw [hg1_13]; exact S.hg13
    hg19       := by rw [hg1_19]; exact S.hg19
    hInferZero := fun h => by cases h
  }⟩

end Proofs.KernelWitness
