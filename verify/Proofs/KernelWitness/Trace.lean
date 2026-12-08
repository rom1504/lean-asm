import Proofs.KernelWitness.ExecKernel

/-!
  `Proofs.KernelWitness.Trace` — Concrete 10-Step Real Wasm32 Allocation Trace
  from `postKernelInit` Building `betaIdType` (`∀ (A : Type 0), A → A`) and
  `betaIdVal` (`(λ (f : ∀ (A : Type 0), A → A), f) (λ (A : Type 0) (x : A), x)`).

  Every allocation step executes the exact compiled Wasm32 bytecode from
  `build/lean_kernel_wasi.wasm` (`$level_mk_succ`, `$expr_mk_sort`, `$expr_mk_bvar`,
  `$expr_mk_forall`, `$expr_mk_lam`, `$expr_intern` [App]) and is verified by
  Lean's kernel by `rfl` alone (no native evaluation, default heartbeat budget).
-/

namespace Proofs.KernelWitness

open Wasm Wasm.Hoare Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.InitValid Proofs.ArenaAlloc

-- =============================================================================
-- 1. Concrete Post-Init Memory & Target Declarations (`polyIdAxDecl`, `betaIdDecl`)
-- =============================================================================

def mInit1 : ByteMem := Kernel.write32 initMem 0x0200000C 0x811C9DC5
def mInit2 : ByteMem := Kernel.write32 mInit1 0x0500000C 0x9E3779B9
def postInitMem : ByteMem := Proofs.MemorySafety.writeCanariesMem Kernel.canaryAddrs mInit2

/-- Dependent polymorphic identity type: `∀ (A : Type 0), A → A`. -/
def betaIdType : VExpr :=
  .forallE 1 (.sort (.succ .zero)) (.forallE 2 (.bvar 0) (.bvar 1) 0) 0

/-- Beta-redex value: `(λ (f : ∀ (A : Type 0), A → A), f) (λ (A : Type 0) (x : A), x)`. -/
def betaIdVal : VExpr :=
  .app
    (.lam 3 betaIdType (.bvar 0) 0)
    (.lam 1 (.sort (.succ .zero)) (.lam 2 (.bvar 0) (.bvar 0) 0) 0)

/-- Concrete closed `axiom` declaration for `∀ (A : Type 0), A → A`. -/
def polyIdAxDecl : VDecl :=
  .axiom 1 [] betaIdType

/-- Concrete closed `defn` declaration exercising `Type 0`, `∀`, `λ`, `App`, and beta reduction. -/
def betaIdDecl : VDecl :=
  .defn 1 [] betaIdType betaIdVal 0

/-- Concrete `F3DeclReq` for `polyIdAxDecl` (uses `typeE = 5`). -/
def polyIdAxReq : F3DeclReq :=
  { kind := 1, name := 1, lpsOff := 0, lpsLen := 0, typeE := 5, valE := 0, hints := 0, reqProp := 0 }

/-- Concrete `F3DeclReq` for `betaIdDecl` (uses `typeE = 5`, `valE = 9`). -/
def betaIdReq : F3DeclReq :=
  { kind := 2, name := 1, lpsOff := 0, lpsLen := 0, typeE := 5, valE := 9, hints := 0, reqProp := 0 }

-- =============================================================================
-- 2. Concrete 10-Step Real Wasm32 Allocation Chain from `postInitMem`
-- =============================================================================

private def extractG (o : Option (List UInt32 × (Nat → UInt32) × ByteMem)) : Nat → UInt32 :=
  match o with | some (_, g, _) => g | none => postInitGlobals

private def extractM (o : Option (List UInt32 × (Nat → UInt32) × ByteMem)) : ByteMem :=
  match o with | some (_, _, m) => m | none => postInitMem

private theorem exec_eq_of_fst {o : Option (List UInt32 × (Nat → UInt32) × ByteMem)} {rs : List UInt32}
    (h : o.map Prod.fst = some rs) :
    o = some (rs, extractG o, extractM o) := by
  cases o with
  | none => cases h
  | some x =>
    rcases x with ⟨rs', g', m'⟩
    simp only [Option.map_some, Option.some.injEq] at h
    subst h; rfl

def step1 : Option (List UInt32 × (Nat → UInt32) × ByteMem) :=
  byteExecRaw verticalEnv 100 rawBody_level_mk_succ [0] postInitGlobals postInitMem
def g1 : Nat → UInt32 := extractG step1
def m1 : ByteMem := extractM step1

def step2 : Option (List UInt32 × (Nat → UInt32) × ByteMem) :=
  byteExecRaw allKernelEnv 250 spec_66.rawBytes [1] g1 m1
def g2 : Nat → UInt32 := extractG step2
def m2 : ByteMem := extractM step2

def step3 : Option (List UInt32 × (Nat → UInt32) × ByteMem) :=
  byteExecRaw allKernelEnv 250 spec_64.rawBytes [0] g2 m2
def g3 : Nat → UInt32 := extractG step3
def m3 : ByteMem := extractM step3

def step4 : Option (List UInt32 × (Nat → UInt32) × ByteMem) :=
  byteExecRaw allKernelEnv 250 spec_64.rawBytes [1] g3 m3
def g4 : Nat → UInt32 := extractG step4
def m4 : ByteMem := extractM step4

def step5 : Option (List UInt32 × (Nat → UInt32) × ByteMem) :=
  byteExecRaw allKernelEnv 250 spec_73.rawBytes [2, 2, 3, 0] g4 m4
def g5 : Nat → UInt32 := extractG step5
def m5 : ByteMem := extractM step5

def step6 : Option (List UInt32 × (Nat → UInt32) × ByteMem) :=
  byteExecRaw allKernelEnv 250 spec_73.rawBytes [1, 1, 4, 0] g5 m5
def g6 : Nat → UInt32 := extractG step6
def m6 : ByteMem := extractM step6

def step7 : Option (List UInt32 × (Nat → UInt32) × ByteMem) :=
  byteExecRaw allKernelEnv 250 spec_72.rawBytes [2, 2, 2, 0] g6 m6
def g7 : Nat → UInt32 := extractG step7
def m7 : ByteMem := extractM step7

def step8 : Option (List UInt32 × (Nat → UInt32) × ByteMem) :=
  byteExecRaw allKernelEnv 250 spec_72.rawBytes [1, 1, 6, 0] g7 m7
def g8 : Nat → UInt32 := extractG step8
def m8 : ByteMem := extractM step8

def step9 : Option (List UInt32 × (Nat → UInt32) × ByteMem) :=
  byteExecRaw allKernelEnv 250 spec_72.rawBytes [3, 5, 2, 0] g8 m8
def g9 : Nat → UInt32 := extractG step9
def m9 : ByteMem := extractM step9

def witnessAppHash : UInt32 := hashMixVal (hashMixVal 260 8) 7

def step10 : Option (List UInt32 × (Nat → UInt32) × ByteMem) :=
  byteExecRaw allKernelEnv 250 spec_55.rawBytes [4, 8, 7, 0, 0, witnessAppHash, 0, 0] g9 m9
def g10 : Nat → UInt32 := extractG step10
def m10 : ByteMem := extractM step10

set_option maxRecDepth 8192 in
theorem step1_exec : step1 = some ([1], g1, m1) := exec_eq_of_fst rfl
set_option maxRecDepth 8192 in
theorem step2_exec : step2 = some ([1], g2, m2) := exec_eq_of_fst rfl
set_option maxRecDepth 8192 in
theorem step3_exec : step3 = some ([2], g3, m3) := exec_eq_of_fst rfl
set_option maxRecDepth 8192 in
theorem step4_exec : step4 = some ([3], g4, m4) := exec_eq_of_fst rfl
set_option maxRecDepth 8192 in
theorem step5_exec : step5 = some ([4], g5, m5) := exec_eq_of_fst rfl
set_option maxRecDepth 8192 in
theorem step6_exec : step6 = some ([5], g6, m6) := exec_eq_of_fst rfl
set_option maxRecDepth 8192 in
theorem step7_exec : step7 = some ([6], g7, m7) := exec_eq_of_fst rfl
set_option maxRecDepth 8192 in
theorem step8_exec : step8 = some ([7], g8, m8) := exec_eq_of_fst rfl
set_option maxRecDepth 8192 in
theorem step9_exec : step9 = some ([8], g9, m9) := exec_eq_of_fst rfl
set_option maxRecDepth 8192 in
theorem step10_exec : step10 = some ([9], g10, m10) := exec_eq_of_fst rfl

-- =============================================================================
-- 3. Post-Init Identity & Zero-Region Frame Helper for `postInitMem`
-- =============================================================================

/-- `postInitMem` is the exact memory produced by `postKernelInit_arenaValid` (`I0`). -/
theorem postInitMem_eq_of_init {m1' m2' m_init : ByteMem}
    (hm1 : initMem.store32 0x0200000C 0x811C9DC5 = some m1')
    (hm2 : m1'.store32 0x0500000C 0x9E3779B9 = some m2')
    (hwc : byteExecRaw kernelEnv 100 Generated.rawBody_write_canaries [] postInitGlobals m2' =
      some ([], postInitGlobals, m_init)) :
    m_init = postInitMem := by
  have hm1Eq : m1' = mInit1 := by
    unfold ByteMem.store32 at hm1; split at hm1
    · exact (Option.some.inj hm1).symm
    · cases hm1
  subst hm1Eq
  have hm2Eq : m2' = mInit2 := by
    unfold ByteMem.store32 at hm2; split at hm2
    · exact (Option.some.inj hm2).symm
    · cases hm2
  subst hm2Eq
  have hsz : Kernel.memSizeBytes ≤ mInit2.sizeBytes := by
    simp [mInit2, mInit1, Kernel.write32, initMem]
  obtain ⟨hwcSpec, _⟩ := Proofs.MemorySafety.write_canaries_spec postInitGlobals mInit2 hsz
  have heq := Option.some.inj (hwc.symm.trans hwcSpec)
  exact (Prod.mk.inj (Prod.mk.inj heq).2).2

/-- Helper: `postInitMem.read8 x = 0` outside the two init words and canary addresses. -/
theorem postInitMem_read8_zero {x : UInt32}
    (hx1 : 0x02000010 ≤ x.toNat ∨ x.toNat < 0x0200000C)
    (hx2 : 0x05000010 ≤ x.toNat ∨ x.toNat < 0x0500000C)
    (hcan : ∀ c ∈ Kernel.canaryAddrs, c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ x.toNat ∨ x.toNat < c.toNat)) :
    postInitMem.read8 x = 0 := by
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
      have hstep := ih (Kernel.write32 mem c Kernel.canaryMagic)
        (fun c' hc' => hd c' (List.mem_cons_of_mem c hc'))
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
  rw [postInitMem, hcanDisj Kernel.canaryAddrs mInit2 hcan]
  have hm2 : mInit1.store32 0x0500000C 0x9E3779B9 = some mInit2 := rfl
  have hm1 : initMem.store32 0x0200000C 0x811C9DC5 = some mInit1 := rfl
  have r2 := ByteMem.read8_store32_disjoint (a := x) hm2 (by decide) (by
    have h05 : (0x0500000C : UInt32).toNat = 0x0500000C := by decide
    omega)
  have r1 := ByteMem.read8_store32_disjoint (a := x) hm1 (by decide) (by
    have h02 : (0x0200000C : UInt32).toNat = 0x0200000C := by decide
    omega)
  rw [r2, r1]; rfl

/-- `postInitMem.read32 a = 0` on any 4-byte range disjoint from init words and canaries. -/
theorem postInitMem_read32_zero {a : UInt32} (hnw : a.toNat + 4 ≤ 2 ^ 32)
    (ha1 : 0x02000010 ≤ a.toNat ∨ a.toNat + 4 ≤ 0x0200000C)
    (ha2 : 0x05000010 ≤ a.toNat ∨ a.toNat + 4 ≤ 0x0500000C)
    (hcan : ∀ c ∈ Kernel.canaryAddrs, c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ a.toNat ∨ a.toNat + 4 ≤ c.toNat)) :
    postInitMem.read32 a = 0 := by
  have hb : ∀ k : Nat, k < 4 → postInitMem.read8 (a + UInt32.ofNat k) = 0 := by
    intro k hk
    have hak : (a + UInt32.ofNat k).toNat = a.toNat + k := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat']
      have : k % 2 ^ 32 = k := Nat.mod_eq_of_lt (by omega)
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    exact postInitMem_read8_zero (by omega) (by omega) (fun c hc => by
      have ⟨h1, h2⟩ := hcan c hc; exact ⟨h1, by omega⟩)
  simp only [ByteMem.read32]
  have b0 : postInitMem.read8 a = 0 := by simpa using hb 0 (by omega)
  have b1 : postInitMem.read8 (a + 1) = 0 := hb 1 (by omega)
  have b2 : postInitMem.read8 (a + 2) = 0 := hb 2 (by omega)
  have b3 : postInitMem.read8 (a + 3) = 0 := hb 3 (by omega)
  rw [b0, b1, b2, b3]; rfl

end Proofs.KernelWitness
