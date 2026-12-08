import Proofs.InitValid
import Proofs.VerticalF3Split.Entrypoints

namespace VerticalSoundnessF3

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3
open Proofs.InitValid

-- =============================================================================
-- 4. Inductive Multi-Declaration Kernel Soundness: `Init → AddDecl* → ValidEnv`
-- =============================================================================

/--
  Inductive invariant of the Wasm32 kernel state across an arbitrary sequence
  of accepted F3 declarations (`[d₁, ..., dₙ]`).
-/
structure F3KernelState (m : ByteMem) (g : Nat → UInt32) (env : VEnv) where
  arena        : ArenaValid m g env []
  validEnv     : Spec.ValidEnv env
  hgInit       : 1 < (g 5).toNat ∨ g 40 = 65535
  hclean60     : m.read32 60 = 0
  hdidLtCnt    : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
                   (m.read32 (envHtAddr slot)).toNat < (g 5).toNat
  hAuxDisjExpr : ∀ e : UInt32, arena.exprValid e → ∀ n ls, arena.denoteExpr e = .const n ls →
                   (m.read32 (exprAddr e + 12)).toNat = 0 ∨
                   (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000
  hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
                   let did' := m.read32 (envHtAddr slot)
                   did' ≠ 0 →
                     (m.read32 (declAddr did' + 12)).toNat = 0 ∨
                     (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000

/-- Parameters for a single Wasm32 `$chk_add_decl` (func 257) invocation. -/
structure F3DeclReq where
  kind    : UInt32
  name    : UInt32
  lpsOff  : UInt32
  lpsLen  : UInt32
  typeE   : UInt32
  valE    : UInt32
  hints   : UInt32
  reqProp : UInt32

/--
  Multi-step execution of the real Wasm32 `$chk_add_decl` (func 257) acceptance
  entry point over an arbitrary list of F3 declarations `ds = [d₁, ..., dₙ]`.
-/
inductive ExecDeclSeqF3 (envM : ModuleEnv) :
    ByteMem → (Nat → UInt32) → VEnv → List VDecl → ByteMem → (Nat → UInt32) → VEnv → Prop
  | nil {m g env} :
      ExecDeclSeqF3 envM m g env [] m g env
  | cons {m m1 m' g g1 g' env env' ds f} {req : F3DeclReq} {d : VDecl}
      (hkind : req.kind = 1 ∨ req.kind = 2 ∨ (req.kind = 3 ∧ req.reqProp = 1))
      (hnameLt : req.name.toNat < 2097151)
      (hlpBuf : req.lpsLen.toNat = 0 ∨
        (0x2C ≤ req.lpsOff.toNat ∧ req.lpsOff.toNat + req.lpsLen.toNat * 4 ≤ 0x32800000))
      (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
      (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
      (hnoGrow : ¬(g 40 < (0xFFFFF : UInt32) ∧ g 40 >>> (1 : UInt32) < g 5 + 1))
      (hWf : ∀ (A : ArenaValid m g env []),
        A.exprValid req.typeE ∧ FragmentF3 A req.typeE ∧
        (∀ ty, Spec.HasType env [] (A.denoteExpr req.typeE) (A.denoteExpr ty) →
          A.exprValid ty → Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr ty)) ∧
        exprHasLpBit m req.typeE = false ∧
        (req.kind ≠ 1 →
          A.exprValid req.valE ∧ FragmentF3 A req.valE ∧ exprHasLpBit m req.valE = false ∧
          ((A.denoteExpr req.valE).tag ≠ 5 ∨ (A.denoteExpr req.typeE).tag ≠ 6)) ∧
        d = mkDeclOfKind req.kind req.name (readU32ListFrom m req.lpsOff 0 req.lpsLen.toNat)
              (A.denoteExpr req.typeE) (A.denoteExpr req.valE) req.hints)
      (hExec : byteExecRaw envM f rawBody_chk_add_decl
        [req.kind, req.name, req.lpsOff, req.lpsLen, req.typeE, req.valE, req.hints, req.reqProp]
        g m = some ([1], g1, m1))
      (hRest : ExecDeclSeqF3 envM m1 g1 (d :: env) ds m' g' env') :
      ExecDeclSeqF3 envM m g env (d :: ds) m' g' env'

/--
  Single-step preservation of `F3KernelState` across `$chk_add_decl` (func 257).
-/
theorem f3KernelState_step
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m m1 : ByteMem} {g g1 : Nat → UInt32} {env : VEnv}
    (S : F3KernelState m g env) {req : F3DeclReq} {d : VDecl}
    (hkind : req.kind = 1 ∨ req.kind = 2 ∨ (req.kind = 3 ∧ req.reqProp = 1))
    (hnameLt : req.name.toNat < 2097151)
    (hlpBuf : req.lpsLen.toNat = 0 ∨
      (0x2C ≤ req.lpsOff.toNat ∧ req.lpsOff.toNat + req.lpsLen.toNat * 4 ≤ 0x32800000))
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hWf : ∀ (A : ArenaValid m g env []),
      A.exprValid req.typeE ∧ FragmentF3 A req.typeE ∧
      (∀ ty, Spec.HasType env [] (A.denoteExpr req.typeE) (A.denoteExpr ty) →
        A.exprValid ty → Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr ty)) ∧
      exprHasLpBit m req.typeE = false ∧
      (req.kind ≠ 1 →
        A.exprValid req.valE ∧ FragmentF3 A req.valE ∧ exprHasLpBit m req.valE = false ∧
        ((A.denoteExpr req.valE).tag ≠ 5 ∨ (A.denoteExpr req.typeE).tag ≠ 6)) ∧
      d = mkDeclOfKind req.kind req.name (readU32ListFrom m req.lpsOff 0 req.lpsLen.toNat)
            (A.denoteExpr req.typeE) (A.denoteExpr req.valE) req.hints)
    (hExec : byteExecRaw envM f rawBody_chk_add_decl
      [req.kind, req.name, req.lpsOff, req.lpsLen, req.typeE, req.valE, req.hints, req.reqProp]
      g m = some ([1], g1, m1)) :
    Nonempty (F3KernelState m1 g1 (d :: env)) := by
  obtain ⟨htV, htF3, htTyWhnf, htNoLp, hvInfo, hdEq⟩ := hWf S.arena
  have hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5 := by
    intro slot hs heq
    have hlt := S.hdidLtCnt slot hs
    rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
  obtain ⟨hValid, hValidEnv, hg1, hmag, hslotPres, hdeclOther, hnewLpOff, hnewLpLen,
      A1, _, _, hA1eV, hA1eD⟩ :=
    chk_add_decl_f3_sound hext hc S.arena hkind hnameLt S.hgInit S.hclean60
      htV htF3 htTyWhnf htNoLp hvInfo hlpBuf S.hAuxDisjExpr S.hAuxDisjDecl
      hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hExec
  subst hdEq
  have hg1_5 : g1 5 = g 5 + 1 := by rw [hg1]; simp [setAt]
  have hg1_40 : g1 40 = g 40 := by rw [hg1]; simp [setAt]
  have hcntLt : (g 5).toNat < (g 5 + 1).toNat := by
    have hle := S.arena.decl_cnt_bound
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [UInt32.toNat_add, h1]
    unfold declMaxEntries at hle hgCntBound
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨{
    arena := A1
    validEnv := hValidEnv S.validEnv
    hgInit := by
      rw [hg1_5, hg1_40]
      rcases S.hgInit with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr h2
    hclean60 := by
      have h60 := (read32_eq_of_memAgreeOn hmag (c := 60) (by decide) (by decide) (by decide)).symm
      rw [h60, S.hclean60]
    hdidLtCnt := fun slot hs => by
      rw [hg1_40] at hs
      rw [hg1_5]
      rcases hslotPres slot hs with hsame | hnew
      · rw [hsame]; exact Nat.lt_trans (S.hdidLtCnt slot hs) hcntLt
      · rw [hnew]; exact hcntLt
    hAuxDisjExpr := fun e he n ls hde => by
      rw [hA1eV] at he; rw [hA1eD] at hde
      have hlt := S.arena.expr_valid_lt e he
      have hea := exprAddr_toNat e hlt
      have h8n : (8 : UInt32).toNat = 8 := rfl
      have h12n : (12 : UInt32).toNat = 12 := rfl
      have h8eq : (exprAddr e + 8).toNat = (exprAddr e).toNat + 8 := by
        rw [UInt32.toNat_add, hea, h8n]; unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
      have h12eq : (exprAddr e + 12).toNat = (exprAddr e).toNat + 12 := by
        rw [UInt32.toNat_add, hea, h12n]; unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
      have hr8 : m1.read32 (exprAddr e + 8) = m.read32 (exprAddr e + 8) :=
        (read32_eq_of_memAgreeOn hmag (c := exprAddr e + 8) (by omega) (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
      have hr12 : m1.read32 (exprAddr e + 12) = m.read32 (exprAddr e + 12) :=
        (read32_eq_of_memAgreeOn hmag (c := exprAddr e + 12) (by omega) (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
      rw [hr8, hr12]; exact S.hAuxDisjExpr e he n ls hde
    hAuxDisjDecl := fun slot hs => by
      rw [hg1_40] at hs
      dsimp only
      rcases hslotPres slot hs with hsame | hnew
      · rw [hsame]; intro hne
        have hdlt := (S.arena.env_ht_sound slot hs hne).1
        have hneG5 : m.read32 (envHtAddr slot) ≠ g 5 := hdidFreshSlot slot hs
        rw [hdeclOther _ hdlt hneG5 8 (by decide), hdeclOther _ hdlt hneG5 12 (by decide)]
        exact S.hAuxDisjDecl slot hs hne
      · rw [hnew]; intro _
        rw [hnewLpOff, hnewLpLen]
        rcases hlpBuf with h0 | ⟨_, hhi⟩
        · exact Or.inl h0
        · exact Or.inr hhi
  }⟩

/--
  Inductive soundness over any list of accepted F3 declarations starting from
  any valid `F3KernelState m g env`.
-/
theorem execDeclSeqF3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {m m' : ByteMem} {g g' : Nat → UInt32} {env env' : VEnv} {ds : List VDecl}
    (S : F3KernelState m g env)
    (hSeq : ExecDeclSeqF3 envM m g env ds m' g' env') :
    env' = ds.reverse ++ env ∧
    Nonempty (F3KernelState m' g' env') ∧
    Spec.ValidEnv env' := by
  induction hSeq with
  | nil =>
    exact ⟨rfl, ⟨S⟩, S.validEnv⟩
  | @cons m m1 m' g g1 g' env env' ds f req d hkind hnameLt hlpBuf hgCntGt1 hgCntBound hnoGrow hWf hExec hRest ih =>
    obtain ⟨S1⟩ := f3KernelState_step hext hc S hkind hnameLt hlpBuf hgCntGt1 hgCntBound hnoGrow hWf hExec
    obtain ⟨henv', hS', hVE'⟩ := ih S1
    refine ⟨?_, hS', hVE'⟩
    rw [henv', List.reverse_cons, List.append_assoc]; rfl

/--
  Establishes `F3KernelState m_init postInitGlobals []` with an explicit witness
  that the initial expression arena is empty (`∀ e, ¬S.arena.exprValid e`) and
  only `Level.zero` is valid (`∀ l, S.arena.lvlValid l ↔ l = 0`), directly from
  `Proofs.InitValid.postKernelInit_arenaValid` (`I0`).
-/
theorem postKernelInit_f3State_empty :
    ∃ m1 m2 m_init : ByteMem,
      initMem.store32 0x0200000C 0x811C9DC5 = some m1 ∧
      m1.store32 0x0500000C 0x9E3779B9 = some m2 ∧
      byteExecRaw kernelEnv 100 Generated.rawBody_write_canaries [] postInitGlobals m2 =
        some ([], postInitGlobals, m_init) ∧
      byteExecRaw kernelEnv 130 Generated.rawBody_check_canaries [] postInitGlobals m_init =
        some ([1], postInitGlobals, m_init) ∧
      ∃ S : F3KernelState m_init postInitGlobals [],
        (∀ e, ¬S.arena.exprValid e) ∧ (∀ l, S.arena.lvlValid l ↔ l = 0) := by
  obtain ⟨m1, m2, m_final, hm1, hm2, hwc, ⟨hAV⟩, hcc⟩ := postKernelInit_arenaValid
  -- Identify `m_final = writeCanariesMem Kernel.canaryAddrs m2` via `write_canaries_spec`
  have hm1sz : m1.sizeBytes = Kernel.memSizeBytes := by
    unfold ByteMem.store32 at hm1; split at hm1
    · simpa [initMem] using congrArg ByteMem.sizeBytes (Option.some.inj hm1).symm
    · cases hm1
  have hm2sz : m2.sizeBytes = Kernel.memSizeBytes := by
    unfold ByteMem.store32 at hm2; split at hm2
    · simpa [hm1sz] using congrArg ByteMem.sizeBytes (Option.some.inj hm2).symm
    · cases hm2
  obtain ⟨hwcSpec, _⟩ := Proofs.MemorySafety.write_canaries_spec postInitGlobals m2 (by rw [hm2sz]; exact Nat.le_refl _)
  have hmfEq : m_final = Proofs.MemorySafety.writeCanariesMem Kernel.canaryAddrs m2 := by
    have heq := Option.some.inj (hwc.symm.trans hwcSpec)
    exact (Prod.mk.inj (Prod.mk.inj heq).2).2
  have hcanDisj : ∀ (addrs : List UInt32) (mem : ByteMem) (x : UInt32),
      (∀ c ∈ addrs, c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ x.toNat ∨ x.toNat < c.toNat)) →
      (Proofs.MemorySafety.writeCanariesMem addrs mem).read8 x = mem.read8 x := by
    intro addrs
    induction addrs with
    | nil => intro _ _ _; rfl
    | cons c rest ih =>
      intro mem x hdisj
      have hc := hdisj c List.mem_cons_self
      rw [Proofs.MemorySafety.writeCanariesMem, List.foldl_cons]
      have hstep := ih (Kernel.write32 mem c Kernel.canaryMagic) x
        (fun c' hc' => hdisj c' (List.mem_cons_of_mem c hc'))
      change (Proofs.MemorySafety.writeCanariesMem rest (Kernel.write32 mem c Kernel.canaryMagic)).read8 x = mem.read8 x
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
      rw [hmfEq, hcanDisj Kernel.canaryAddrs m2 (a + UInt32.ofNat k) (fun c hcm => by
        have ⟨hcnw, hcd⟩ := hc c hcm; exact ⟨hcnw, by omega⟩)]
      have ha2 := ByteMem.read8_store32_disjoint (a := a + UInt32.ofNat k) hm2 (by decide) (by
        have h05 : (0x0500000C : UInt32).toNat = 0x0500000C := by decide
        omega)
      have ha1 := ByteMem.read8_store32_disjoint (a := a + UInt32.ofNat k) hm1 (by decide) (by
        have h02 : (0x0200000C : UInt32).toNat = 0x0200000C := by decide
        omega)
      rw [ha2, ha1]; rfl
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
  have hclean60 : m_final.read32 60 = 0 :=
    hzero32 60 (by decide) (by decide) (by decide) (fun c hcm => by
      have ⟨h1, h2⟩ := hcanRange 60 64 (by decide) c hcm
      have h60 : (60 : UInt32).toNat = 60 := rfl
      exact ⟨h1, by omega⟩)
  have heht0 : ∀ slot : UInt32, slot.toNat ≤ (postInitGlobals 40).toNat → m_final.read32 (envHtAddr slot) = 0 := by
    intro slot hs
    have hs' : slot.toNat ≤ 0xFFFF := hs
    have ha := envHtAddr_toNat slot (by omega)
    exact hzero32 (envHtAddr slot) (by omega) (by omega) (by omega) (fun c hcm => by
      have ⟨h1, h2⟩ := hcanRange 0x34800000 0x34840000 (by decide) c hcm
      exact ⟨h1, by omega⟩)
  let hAV0 : ArenaValid m_final postInitGlobals [] [] :=
    mkInitArenaValid hAV.mem_size
      rfl rfl rfl rfl rfl rfl
      (by
        rw [hmfEq, hcanDisj Kernel.canaryAddrs m2 0x37400000 (fun c hcm => by
          have ⟨h1, h2⟩ := hcanRange 0x37400000 0x37400001 (by decide) c hcm
          have haddr : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
          exact ⟨h1, by omega⟩)]
        have ha2 := ByteMem.read8_store32_disjoint (a := 0x37400000) hm2 (by decide) (by decide)
        have ha1 := ByteMem.read8_store32_disjoint (a := 0x37400000) hm1 (by decide) (by decide)
        rw [ha2, ha1]; rfl)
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
      (fun slot hs => heht0 slot hs)
  refine ⟨m1, m2, m_final, hm1, hm2, hwc, hcc, {
    arena := hAV0
    validEnv := Spec.ValidEnv.nil
    hgInit := Or.inr rfl
    hclean60 := hclean60
    hdidLtCnt := fun slot hs => by rw [heht0 slot hs]; decide
    hAuxDisjExpr := fun _ h => by simp [hAV0, mkInitArenaValid] at h
    hAuxDisjDecl := fun slot hs => by dsimp only; rw [heht0 slot hs]; intro h; exact absurd rfl h
  }, fun _ h => h, fun _ => Iff.rfl⟩

/--
  Establishes `F3KernelState m_init postInitGlobals []` directly from
  `Proofs.InitValid.postKernelInit_arenaValid` (`I0`).
-/
theorem postKernelInit_f3State :
    ∃ m1 m2 m_init : ByteMem,
      initMem.store32 0x0200000C 0x811C9DC5 = some m1 ∧
      m1.store32 0x0500000C 0x9E3779B9 = some m2 ∧
      byteExecRaw kernelEnv 100 Generated.rawBody_write_canaries [] postInitGlobals m2 =
        some ([], postInitGlobals, m_init) ∧
      byteExecRaw kernelEnv 130 Generated.rawBody_check_canaries [] postInitGlobals m_init =
        some ([1], postInitGlobals, m_init) ∧
      Nonempty (F3KernelState m_init postInitGlobals []) := by
  obtain ⟨m1, m2, m_init, hm1, hm2, hwc, hcc, S0, _, _⟩ := postKernelInit_f3State_empty
  exact ⟨m1, m2, m_init, hm1, hm2, hwc, hcc, ⟨S0⟩⟩

/--
  **Flagship Theorem F3-14 (`kernel_init_to_valid_env_f3`) — End-to-End
  Multi-Declaration Kernel Soundness (`Init → AddDecl* → ValidEnv`)**:

  Composes `Proofs.InitValid.postKernelInit_arenaValid` (`I0`) with
  `chk_add_decl_f3_sound` by induction on any list of accepted F3 declarations
  `ds = [d₁, ..., dₙ]`:
  Starting from fresh initialized Wasm32 memory (`initMem` → `Name.anonymous` +
  `Level.zero` + real Wasm32 `$write_canaries` → verified by real Wasm32
  `$check_canaries`), executing the real Wasm32 `$chk_add_decl` acceptance entry
  point on `[d₁, ..., dₙ]` yields:
  1. `env_n = [dₙ, ..., d₁]` (`ds.reverse`),
  2. **`ArenaValid m_n g_n [dₙ, ..., d₁] []`** in the final Wasm32 `ByteMem`, AND
  3. **`Spec.ValidEnv [dₙ, ..., d₁]`**!
-/
theorem kernel_init_to_valid_env_f3
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM) :
    ∃ m1 m2 m_init : ByteMem,
      initMem.store32 0x0200000C 0x811C9DC5 = some m1 ∧
      m1.store32 0x0500000C 0x9E3779B9 = some m2 ∧
      byteExecRaw kernelEnv 100 Generated.rawBody_write_canaries [] postInitGlobals m2 =
        some ([], postInitGlobals, m_init) ∧
      byteExecRaw kernelEnv 130 Generated.rawBody_check_canaries [] postInitGlobals m_init =
        some ([1], postInitGlobals, m_init) ∧
      Nonempty (ArenaValid m_init postInitGlobals [] []) ∧
      (∀ (ds : List VDecl) (m_n : ByteMem) (g_n : Nat → UInt32) (env_n : VEnv),
        ExecDeclSeqF3 envM m_init postInitGlobals [] ds m_n g_n env_n →
        env_n = ds.reverse ∧
        Nonempty (ArenaValid m_n g_n ds.reverse []) ∧
        Spec.ValidEnv ds.reverse) := by
  obtain ⟨m1, m2, m_init, hm1, hm2, hwc, hcc, ⟨S0⟩⟩ := postKernelInit_f3State
  refine ⟨m1, m2, m_init, hm1, hm2, hwc, hcc, ⟨S0.arena⟩, ?_⟩
  intro ds m_n g_n env_n hSeq
  obtain ⟨henv, ⟨Sn⟩, hVE⟩ := execDeclSeqF3_sound hext hc S0 hSeq
  simp only [List.append_nil] at henv
  subst henv
  exact ⟨rfl, ⟨Sn.arena⟩, hVE⟩


end VerticalSoundnessF3
