import Proofs.NdjsonEntry.WasiIoHelpers

/-!
  `Proofs.NdjsonEntry.WasiKernelInit` — Wave 28 Track B3:
  Zero-hypothesis real-bytecode `WasiPWP` soundness for `$write_canaries`
  (`GeneratedVerify.spec_8`) and `$kernel_init` (`GeneratedVerify.spec_10`) on
  `verifyTypedKernelEnv`, establishing `CanariesIntact` + `WasiArenaInv st'.mem g' []`
  from fresh Wasm32 initial state `(initMem, initGlobals)` (modulo `WasiScratchRegion`).
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.TypedDecode Kernel Spec Generated.Vertical GeneratedVerify
open Proofs.VerticalCore Proofs.VerticalF3

local macro "wstep" : tactic => `(tactic| (refine wpwp_prim rfl ?_; dsimp only))

-- =============================================================================
-- 1. `$write_canaries` (`spec_8`) Real-Bytecode `WasiPWP`
-- =============================================================================

private theorem writeCanaries_wpwp_aux {host tenv loc g QExit} :
    ∀ (addrs : List UInt32) (m0 : ByteMem),
      (∀ c ∈ addrs, c.toNat + 4 ≤ 2 ^ 32) →
      WasiPWP host tenv ((Proofs.MemorySafety.writeCanaryInstrs addrs).map liftInstr)
        { locals := loc, globals := liftLocals g, mem := m0, stack := [] }
        (fun c st' => c = .normal ∧ st'.stack = [] ∧ st'.globals = liftLocals g ∧
          st'.mem.sizeBytes = m0.sizeBytes ∧
          (∀ a : UInt32, (∀ c ∈ addrs, ¬ (c.toNat ≤ a.toNat ∧ a.toNat < c.toNat + 4)) →
            st'.mem.read8 a = m0.read8 a) ∧
          (∀ c ∈ addrs, (∀ c' ∈ addrs, c' ≠ c → c'.toNat + 4 ≤ c.toNat ∨ c.toNat + 4 ≤ c'.toNat) →
            c.toNat + 4 ≤ 2 ^ 32 → st'.mem.read32 c = Kernel.canaryMagic)) QExit
  | [], m0, _ => by
    simp only [Proofs.MemorySafety.writeCanaryInstrs, List.map_nil]
    apply wpwp_nil; exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => nomatch h⟩
  | a :: rest, m0, hnwAll => by
    simp only [Proofs.MemorySafety.writeCanaryInstrs, List.map_cons, liftInstr]
    wstep; wstep; apply wpwp_store32; intro m1 hst1
    refine wpwp_conseq (writeCanaries_wpwp_aux rest m1 (fun c hc => hnwAll c (List.mem_cons_of_mem _ hc))) ?_ (fun _ _ h => h)
    intro c st' ⟨hc, hstk, hg, hsz, hag, hcan⟩
    refine ⟨hc, hstk, hg, hsz.trans (ByteMem.store32_sizeBytes hst1), ?_, ?_⟩
    · intro x hx
      rw [hag x (fun c' hc' => hx c' (List.mem_cons_of_mem _ hc'))]
      exact ByteMem.read8_store32_disjoint hst1 (hnwAll a List.mem_cons_self) (by
        have hnot := hx a List.mem_cons_self; omega)
    · intro c hcMem hdisj hnw
      rcases List.mem_cons.mp hcMem with rfl | hcRest
      · by_cases hcInRest : c ∈ rest
        · exact hcan c hcInRest (fun c' hc' hne => hdisj c' (List.mem_cons_of_mem _ hc') hne) hnw
        · have hAg4' : ∀ k : Nat, k < 4 → st'.mem.read8 (c + UInt32.ofNat k) = m1.read8 (c + UInt32.ofNat k) := by
            intro k hk
            apply hag; intro c' hc' hIn
            have hne : c' ≠ c := fun h => hcInRest (h ▸ hc')
            have hd := hdisj c' (List.mem_cons_of_mem _ hc') hne
            have hck : (c + UInt32.ofNat k).toNat = c.toNat + k := by
              have hkn : (UInt32.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
              rw [UInt32.toNat_add, hkn]; omega
            rw [hck] at hIn; omega
          have hEq32 : st'.mem.read32 c = m1.read32 c := by
            unfold ByteMem.read32
            rw [show st'.mem.read8 c = m1.read8 c by simpa using hAg4' 0 (by decide),
                show st'.mem.read8 (c + 1) = m1.read8 (c + 1) from hAg4' 1 (by decide),
                show st'.mem.read8 (c + 2) = m1.read8 (c + 2) from hAg4' 2 (by decide),
                show st'.mem.read8 (c + 3) = m1.read8 (c + 3) from hAg4' 3 (by decide)]
          rw [hEq32, ByteMem.read32_store32_same hst1 hnw]
      · exact hcan c hcRest (fun c' hc' hne => hdisj c' (List.mem_cons_of_mem _ hc') hne) hnw

-- =============================================================================
-- 2. `$kernel_init` (`spec_10`) Real-Bytecode Decode & `WasiPWP`
-- =============================================================================

/-- Exact decoded `TInstr` body of `$kernel_init` (`GeneratedVerify.spec_10`). -/
def kernelInitTInstrs : List TInstr :=
  [ .i32Const 0, .i32Const 0, .i32Const 64, .memoryFill,
    .i32Const 0x00010000, .globalSet 0,
    .i32Const 1, .globalSet 1, .i32Const 1, .globalSet 2, .i32Const 1, .globalSet 3,
    .i32Const 0x5C000000, .globalSet 4, .i32Const 1, .globalSet 5, .i32Const 0, .globalSet 6,
    .i32Const 1, .globalSet 7, .i32Const 1, .globalSet 8,
    .i32Const 0x39C00000, .i32Const 0, .i32Store 2 0,
    .i32Const 0x3A000000, .globalSet 9, .i32Const 0x3B000000, .globalSet 10,
    .i32Const 1, .globalSet 11, .i32Const 1, .globalSet 12,
    .i32Const 0x7FFFFFFF, .globalSet 13, .i32Const 1, .globalSet 14, .i32Const 0, .globalSet 15,
    .globalGet 16,
    .ifElse .empty
      [ .globalGet 17, .i32Const 1, .i32Add, .i32Const 2, .i32Shl, .localSet 0,
        .localGet 0, .i32Const 0x00FFFFFC, .i32GtU, .ifElse .empty [.i32Const 0x00FFFFFC, .localSet 0] [],
        .i32Const 0x04000000, .i32Const 0, .localGet 0, .memoryFill,
        .globalGet 18, .i32Const 1, .i32Add, .i32Const 2, .i32Shl, .localSet 0,
        .localGet 0, .i32Const 0x007FFFFC, .i32GtU, .ifElse .empty [.i32Const 0x007FFFFC, .localSet 0] [],
        .i32Const 0x06000000, .i32Const 0, .localGet 0, .memoryFill,
        .globalGet 19, .i32Const 1, .i32Add, .i32Const 2, .i32Shl, .localSet 0,
        .localGet 0, .i32Const 0x04000000, .i32GtU, .ifElse .empty [.i32Const 0x04000000, .localSet 0] [],
        .i32Const 0x44000000, .i32Const 0, .localGet 0, .memoryFill,
        .globalGet 20, .i32Const 1, .i32Add, .i32Const 2, .i32Shl, .localSet 0,
        .localGet 0, .i32Const 0x007FFFFC, .i32GtU, .ifElse .empty [.i32Const 0x007FFFFC, .localSet 0] [],
        .i32Const 0x34800000, .i32Const 0, .localGet 0, .memoryFill,
        .i32Const 0x35000000, .i32Const 0, .i32Const 0x03FFFFFC, .memoryFill,
        .i32Const 0x62000000, .i32Const 0, .i32Const 0x007FFFFC, .memoryFill ] [],
    .i32Const 0xFFFF, .globalSet 17, .i32Const 0xFFFF, .globalSet 18,
    .i32Const 0x3FFFF, .globalSet 19, .i32Const 0xFFFF, .globalSet 20, .i32Const 1, .globalSet 16,
    .i32Const 0x02000000, .i32Const 0, .i32Store 2 0,
    .i32Const 0x02000004, .i32Const 0, .i32Store 2 0,
    .i32Const 0x02000008, .i32Const 0, .i32Store 2 0,
    .i32Const 0x0200000C, .i32Const 0x811C9DC5, .i32Store 2 0,
    .i32Const 0x05000000, .i32Const 0, .i32Store 2 0,
    .i32Const 0x05000004, .i32Const 0, .i32Store 2 0,
    .i32Const 0x05000008, .i32Const 0, .i32Store 2 0,
    .i32Const 0x0500000C, .i32Const 0x9E3779B9, .i32Store 2 0,
    .call 8 ]

set_option maxRecDepth 8192 in
theorem decode_kernel_init :
    TypedDecode.decodeTypedBody GeneratedVerify.spec_10.rawBytes =
      some ⟨[.i32], kernelInitTInstrs⟩ := by
  rw [← decodeTypedBodyFast_eq]; rfl

private theorem wpwp_memoryFill {host tenv is loc g m dst val len Q QExit}
    (h : ∀ m', m.fillBytes dst val len = some m' →
      WasiPWP host tenv is { locals := loc, globals := g, mem := m', stack := [] } Q QExit) :
    WasiPWP host tenv (.memoryFill :: is)
      { locals := loc, globals := g, mem := m, stack := [.i32 len, .i32 val, .i32 dst] } Q QExit := by
  apply wpwp_cons; intro fuel
  cases fuel with | zero => trivial | succ _ =>
  simp only [wasiEvalInstr, evalTypedPrim]
  cases hf : m.fillBytes dst val len with
  | none => trivial
  | some m' => exact h m' hf

private theorem canaryAddrs_pairwise_disjoint :
    ∀ c ∈ Kernel.canaryAddrs, ∀ c' ∈ Kernel.canaryAddrs, c' ≠ c →
      c'.toNat + 4 ≤ c.toNat ∨ c.toNat + 4 ≤ c'.toNat := by
  intro c hc c' hc' hne
  simp only [Kernel.canaryAddrs, List.mem_cons, List.not_mem_nil, or_false] at hc hc'
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl hne | decide

private theorem canaryAddrs_noWrap : ∀ c ∈ Kernel.canaryAddrs, c.toNat + 4 ≤ 2 ^ 32 := by
  intro c hc
  simp only [Kernel.canaryAddrs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  decide

/-- 9. `$kernel_init` (`spec_10`) real-bytecode `WasiPWP` contract on `verifyTypedKernelEnv`. -/
theorem verify_kernel_init_wpwp (host : WasiHost) (m0 : ByteMem) (g0 : Nat → UInt32)
    (hSz : m0.sizeBytes = Kernel.memSizeBytes)
    (hZero : ∀ a : UInt32, ¬ WasiScratchRegion a.toNat → m0.read8 a = 0)
    (hg0 : g0 = Proofs.InitValid.initGlobals) :
    ∃ spec body, verifyTypedKernelEnv.funcs FuncId.kernel_init = some spec ∧
      spec.sig = { paramTypes := [], resultTypes := [] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host verifyTypedKernelEnv body.instrs
        { locals := initTypedLocals [] body.localTypes, globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧ st'.stack = [] ∧
          ∃ g', st'.globals = liftLocals g' ∧ WasiArenaInv st'.mem g' [])
        (fun ec _ => ec ≠ 0) := by
  subst hg0
  refine ⟨liftSpec GeneratedVerify.spec_10, _, verifyTyped_funcs verifyKernelEnv_kernel_init, rfl, decode_kernel_init, ?_⟩
  unfold kernelInitTInstrs
  wstep; wstep; wstep
  apply wpwp_memoryFill; intro m1 hf1
  repeat (wstep; wstep; rw [liftLocals_setAt])
  wstep; wstep; apply wpwp_store32; intro m2 hst2
  repeat (wstep; wstep; rw [liftLocals_setAt])
  wstep; simp only [liftLocals, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Proofs.InitValid.initGlobals]
  apply wpwp_ifElse_void
  · intro h; simp at h
  · intro _; apply wpwp_nil
    repeat (wstep; wstep; rw [liftLocals_setAt])
    wstep; wstep; apply wpwp_store32; intro m3 hst3
    wstep; wstep; apply wpwp_store32; intro m4 hst4
    wstep; wstep; apply wpwp_store32; intro m5 hst5
    wstep; wstep; apply wpwp_store32; intro m6 hst6
    wstep; wstep; apply wpwp_store32; intro m7 hst7
    wstep; wstep; apply wpwp_store32; intro m8 hst8
    wstep; wstep; apply wpwp_store32; intro m9 hst9
    wstep; wstep; apply wpwp_store32; intro m10 hst10
    have hWcDec : TypedDecode.decodeTypedBody GeneratedVerify.spec_8.rawBytes =
        some (liftBody ⟨0, Proofs.MemorySafety.writeCanaryInstrs Kernel.canaryAddrs⟩) := by
      rw [verify_spec_8_raw]; exact TypedDecode.decodeBody_implies_typed Proofs.MemorySafety.decode_write_canaries
    refine wpwp_call_defined (by decide) (args := []) (callerStk := [])
      (verifyTyped_funcs verifyKernelEnv_write_canaries) hWcDec rfl rfl
      (wpwp_conseq (writeCanaries_wpwp_aux Kernel.canaryAddrs m10 canaryAddrs_noWrap) ?_ (fun _ _ h => h))
    intro c st' ⟨hc, hstk, hg', hsz', hag', hcan'⟩
    refine ⟨Or.inl hc, fun retVals htk _ => ?_⟩
    have hnr8 : GeneratedVerify.spec_8.numResults = 0 := rfl
    rw [hstk] at htk; simp only [liftSpec, List.length_replicate, hnr8, takeTypedVals, Option.some.injEq] at htk
    subst htk
    apply wpwp_nil
    refine ⟨Or.inl rfl, rfl, _, hg', ?_⟩
    have hCanIntact : CanariesIntact ⟨fun _ => 0, fun _ => 0, st'.mem, []⟩ := fun c hcMem =>
      hcan' c hcMem (canaryAddrs_pairwise_disjoint c hcMem) (canaryAddrs_noWrap c hcMem)
    have hm10Zero : ∀ a : UInt32,
        64 ≤ a.toNat → ¬ WasiScratchRegion a.toNat →
        ¬ (0x02000000 ≤ a.toNat ∧ a.toNat < 0x02000010) →
        ¬ (0x05000000 ≤ a.toNat ∧ a.toNat < 0x05000010) →
        ¬ (0x39C00000 ≤ a.toNat ∧ a.toNat < 0x39C00004) →
        m10.read8 a = 0 := by
      intro a h64 hscr hnm hlvl hga
      have hdisj : ∀ {m m' : ByteMem} {addr v : UInt32} (n : Nat),
          m.store32 addr v = some m' → addr.toNat = n → n + 4 ≤ 2 ^ 32 →
          (a.toNat < n ∨ n + 4 ≤ a.toNat) → m'.read8 a = m.read8 a :=
        fun _ hs heq hnw hd => ByteMem.read8_store32_disjoint hs (by omega) (by omega)
      rw [hdisj 0x0500000C hst10 (by decide) (by decide) (by omega),
          hdisj 0x05000008 hst9  (by decide) (by decide) (by omega),
          hdisj 0x05000004 hst8  (by decide) (by decide) (by omega),
          hdisj 0x05000000 hst7  (by decide) (by decide) (by omega),
          hdisj 0x0200000C hst6  (by decide) (by decide) (by omega),
          hdisj 0x02000008 hst5  (by decide) (by decide) (by omega),
          hdisj 0x02000004 hst4  (by decide) (by decide) (by omega),
          hdisj 0x02000000 hst3  (by decide) (by decide) (by omega),
          hdisj 0x39C00000 hst2  (by decide) (by decide) (by omega),
          ByteMem.read8_fillBytes_disjoint hf1 (Or.inr (by
            have h0n : (0 : UInt32).toNat = 0 := rfl; have h64n : (64 : UInt32).toNat = 64 := rfl; omega))]
      exact hZero a hscr
    have hRead32Zero : ∀ addr : UInt32,
        64 ≤ addr.toNat → addr.toNat + 4 ≤ 2 ^ 32 →
        (∀ k < 4, ¬ WasiScratchRegion (addr.toNat + k)) →
        (∀ k < 4, ¬ (0x02000000 ≤ addr.toNat + k ∧ addr.toNat + k < 0x02000010)) →
        (∀ k < 4, ¬ (0x05000000 ≤ addr.toNat + k ∧ addr.toNat + k < 0x05000010)) →
        (∀ k < 4, ¬ (0x39C00000 ≤ addr.toNat + k ∧ addr.toNat + k < 0x39C00004)) →
        (∀ k < 4, ∀ c ∈ Kernel.canaryAddrs, ¬ (c.toNat ≤ addr.toNat + k ∧ addr.toNat + k < c.toNat + 4)) →
        st'.mem.read32 addr = 0 := by
      intro addr h64 hnw h1 h2 h3 h4 h5
      have hb : ∀ k < 4, st'.mem.read8 (addr + UInt32.ofNat k) = 0 := fun k hk => by
        have hka : (addr + UInt32.ofNat k).toNat = addr.toNat + k := by
          have hkn : (UInt32.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
          rw [UInt32.toNat_add, hkn]; omega
        rw [hag' _ (fun c hc => by rw [hka]; exact h5 k hk c hc)]
        exact hm10Zero _ (by rw [hka]; omega) (by rw [hka]; exact h1 k hk)
          (by rw [hka]; exact h2 k hk) (by rw [hka]; exact h3 k hk) (by rw [hka]; exact h4 k hk)
      unfold ByteMem.read32
      rw [show st'.mem.read8 addr = 0 by simpa using hb 0 (by decide),
          show st'.mem.read8 (addr + 1) = 0 from hb 1 (by decide),
          show st'.mem.read8 (addr + 2) = 0 from hb 2 (by decide),
          show st'.mem.read8 (addr + 3) = 0 from hb 3 (by decide)]; rfl
    have hSzFinal : Kernel.memSizeBytes ≤ st'.mem.sizeBytes := by
      rw [hsz', ByteMem.store32_sizeBytes hst10, ByteMem.store32_sizeBytes hst9,
          ByteMem.store32_sizeBytes hst8, ByteMem.store32_sizeBytes hst7,
          ByteMem.store32_sizeBytes hst6, ByteMem.store32_sizeBytes hst5,
          ByteMem.store32_sizeBytes hst4, ByteMem.store32_sizeBytes hst3,
          ByteMem.store32_sizeBytes hst2, ByteMem.fillBytes_sizeBytes hf1, hSz]
      exact Nat.le_refl _
    refine ⟨canariesIntact_of_mem_eq rfl hCanIntact, Spec.ValidEnv.nil, st'.mem, rfl, fun _ _ => rfl, ⟨?_⟩⟩
    exact Proofs.InitValid.mkInitArenaValid hSzFinal
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by
          rw [hag' 0x37400000 (by
            intro c hc
            simp only [Kernel.canaryAddrs, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            decide)]
          exact hm10Zero 0x37400000 (by decide) (by simp [WasiScratchRegion]) (by decide) (by decide) (by decide))
        (fun slot hs => by
          have ha := lvlHtAddr_toNat slot (Nat.le_trans hs (by decide))
          refine hRead32Zero (lvlHtAddr slot) (by omega) (by omega)
            (fun k hk => by simp only [WasiScratchRegion]; omega)
            (fun k hk => by omega) (fun k hk => by omega) (fun k hk => by omega) (fun k hk c hc => ?_)
          simp only [Kernel.canaryAddrs, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          · simp only [UInt32.toNat_ofNat]; omega)
        (by
          have ha := sortL1Addr_toNat 0 (by decide)
          have h0n : (0 : UInt32).toNat = 0 := rfl; rw [h0n] at ha
          refine hRead32Zero (sortL1Addr 0) (by omega) (by omega)
            (fun k hk => by simp only [WasiScratchRegion]; omega)
            (fun k hk => by omega) (fun k hk => by omega) (fun k hk => by omega) (fun k hk c hc => ?_)
          simp only [Kernel.canaryAddrs, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          · simp only [UInt32.toNat_ofNat]; omega)
        (fun slot hs => by
          have ha := envHtAddr_toNat slot (Nat.le_trans hs (by decide))
          refine hRead32Zero (envHtAddr slot) (by omega) (by omega)
            (fun k hk => by simp only [WasiScratchRegion]; omega)
            (fun k hk => by omega) (fun k hk => by omega) (fun k hk => by omega) (fun k hk c hc => ?_)
          simp only [Kernel.canaryAddrs, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          · simp only [UInt32.toNat_ofNat]; omega)

end Proofs.NdjsonEntry
