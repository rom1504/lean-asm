import Proofs.Completeness.MultiAppSpine

/-!
  `Proofs.Completeness.MultiAppComplete` — Arbitrary-Depth (`n ≥ 1`) Spine Completeness
  for `$chk_infer_app` (`spec_234`, `chkInferAppInstrs`, 847 bytes) on
  `Generated.All.allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.InferAppBinder

set_option maxRecDepth 8192 in
/-- **Multi-Argument (`n ≥ 1`) Real-Bytecode `$chk_infer_app` (`spec_234`) Body Completeness**
    on `allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
theorem chk_infer_app_n_complete_allKernelEnv
    {m g env l1 e1 l2 e2 l3 e3 dRem n} (S : CompleteState m g env) (B : ArenaBudget m g l1 e1 dRem)
    {nodeAt : Nat → UInt32} (hnPos : 1 ≤ n) (hnLt : n < 2 ^ 20)
    (hsp : AppSpine S.f3.arena n nodeAt)
    (hSpLo : 0x3B000000 ≤ (g 10).toNat) (hSpHi : (g 10).toNat + n * 4 ≤ 1006632944)
    (InvI : Nat → Nat → UInt32 → (Nat → UInt32) → ByteMem → Prop)
    (hHead : ∀ (mW : ByteMem), mW.sizeBytes = m.sizeBytes →
      (∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → mW.read8 x = m.read8 x) →
      ∃ bodyI : FuncBody, Decode.decodeBody rawBody_infer_type = some bodyI ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [nodeAt n], setAt g 10 (g 10 + UInt32.ofNat n <<< 2), mW, []⟩)
        bodyI.instrs
        (FuncPost (fun st1 => ∃ fnTy : UInt32, fnTy ≠ 0 ∧ st1.stack = [fnTy] ∧
          InvI 0 0 fnTy st1.globals st1.mem)))
    (hLoop : MultiAppLoopContract (l2 := l2) (e2 := e2) (l3 := l3) (e3 := e3) (dRem := dRem) S (nodeAt 0) n InvI) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [nodeAt 0], g, m, []⟩) chkInferAppInstrs
      (FuncPost (fun st' => ∃ ty : UInt32, ty ≠ 0 ∧ st'.stack = [ty] ∧
        ArenaBudget st'.mem st'.globals l3 e3 dRem ∧
        ∃ S' : CompleteState st'.mem st'.globals env,
          ArenaMono S.f3.arena S'.f3.arena ∧ S'.f3.arena.exprValid ty ∧
          Spec.HasType env [] (S.f3.arena.denoteExpr (nodeAt 0)) (S'.f3.arena.denoteExpr ty))) := by
  have hsub := subVertical_allKernelEnv
  have h117 : allKernelEnv FuncId.r2_ctx_get = some { numParams := 0, numResults := 1, rawBytes := rawBody_r2_ctx_get } := hsub.get (by decide) rfl
  have h121 : allKernelEnv FuncId.r2_ctx_for = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_ctx_for } := hsub.get (by decide) rfl
  have h185 : allKernelEnv FuncId.whnf = some { numParams := 1, numResults := 1, rawBytes := rawBody_whnf } := hsub.get (by decide) rfl
  have h206 : allKernelEnv FuncId.chk_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := hsub.get (by decide) rfl
  have h207 : allKernelEnv FuncId.chk_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a } := hsub.get (by decide) rfl
  have h208 : allKernelEnv FuncId.chk_expr_b = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_b } := hsub.get (by decide) rfl
  have h209 : allKernelEnv FuncId.chk_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_c } := hsub.get (by decide) rfl
  have h230 : allKernelEnv FuncId.chk_infer_cache_get = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_infer_cache_get } := hsub.get (by decide) rfl
  have h231 : allKernelEnv FuncId.chk_infer_cache_put = some { numParams := 3, numResults := 0, rawBytes := rawBody_chk_infer_cache_put } := hsub.get (by decide) rfl
  have h244 : allKernelEnv FuncId.infer_type = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := hsub.get (by decide) rfl
  have hms : Kernel.memSizeBytes = 2147483648 := rfl; have hsz := S.f3.arena.mem_size
  have h2s : (2 : UInt32) &&& 31 = 2 := by decide
  have hnNat : (UInt32.ofNat n).toNat = n := by change n % 2 ^ 32 = n; exact Nat.mod_eq_of_lt (by omega)
  have hCtxGet0 : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [], g, m, []⟩) ctxGetInstrs
      (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m)) := by
    rintro _ rfl; unfold ctxGetInstrs FuncPost; apply wp_globalGet; rw [B.lctxEmpty]; apply wp_i32Eqz
    apply wp_ifElse_true (by decide); apply wp_i32Const; apply wp_ret; exact ⟨Or.inr rfl, rfl, rfl, rfl⟩
  rintro _ rfl; unfold chkInferAppInstrs FuncPost
  apply wp_globalGet; apply wp_localSet; apply wp_globalGet; apply wp_localSet
  refine wp_loop (fun s => s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧ s.locals 0 = nodeAt 0 ∧ s.locals 1 = g 10)
    (fun _ => 0) ⟨rfl, rfl, rfl, by simp [setAt, initLocals], by simp [setAt]⟩ ?_
  intro _ s ⟨⟨hgs, hms', hstks, hl0, hl1⟩, _⟩
  rcases s with ⟨loc, gs, ms, stks⟩; dsimp only at hgs hms' hstks hl0 hl1; cases hgs; cases hms'; cases hstks
  apply wp_globalGet; apply wp_localSet; apply wp_localGet; apply wp_localSet
  apply wp_i32Const; apply wp_localSet; apply wp_i32Const; apply wp_localSet
  refine wp_call h117 decode_r2_ctx_get (by rfl) (hCtxGet0 _ rfl) ?_
  rintro stG ⟨hstkG, hgG, hmG⟩; rw [hgG, hmG]; refine ⟨[0], by rw [hstkG]; rfl, ?_⟩; apply wp_localSet
  -- 1. Spine-collection loop (`k = 0 .. n`)
  apply wp_block
  let spineInv : StatePred := fun sp =>
    sp.stack = [] ∧ sp.locals 0 = nodeAt 0 ∧ sp.locals 1 = g 10 ∧ sp.locals 2 = g 10 ∧ sp.locals 10 = 0 ∧
    sp.mem.sizeBytes = m.sizeBytes ∧
    (∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → sp.mem.read8 x = m.read8 x) ∧
    ∃ k ≤ n, sp.locals 3 = nodeAt k ∧ sp.locals 4 = UInt32.ofNat k ∧
      sp.globals = setAt g 10 (g 10 + UInt32.ofNat k <<< 2)
  refine wp_loop spineInv (fun sp => n - (sp.locals 4).toNat)
    ⟨rfl, by simp [setAt, hl0], by simp [setAt, hl1], by simp [setAt], by simp [setAt], rfl, fun _ _ => rfl,
     0, Nat.zero_le n, by simp [setAt, hl0], by simp [setAt], by funext i; by_cases hi : i = 10 <;> simp [setAt, hi]⟩ ?_
  intro _ sp ⟨⟨hspStk, hsp0, hsp1, hsp2, hsp10, hszW, hmemW, k, hkLe, hsl3, hsl4, hsg⟩, hspMeas⟩
  rcases sp with ⟨sloc, sgs, sms, sstks⟩; dsimp only at hspStk hsp0 hsp1 hsp2 hsp10 hszW hmemW hsl3 hsl4 hsg hspMeas; cases hspStk; cases hsg
  have hkNat : (UInt32.ofNat k).toNat = k := by change k % 2 ^ 32 = k; exact Nat.mod_eq_of_lt (by omega)
  have hkShl : (UInt32.ofNat k <<< 2).toNat = k * 4 := by
    rw [UInt32.toNat_shiftLeft, hkNat]; have h2 : (2 : UInt32).toNat % 32 = 2 := (by decide); rw [h2, Nat.shiftLeft_eq]; omega
  obtain ⟨S_W, hMonoW⟩ := completeState_of_workStackB_mod (g' := setAt g 10 (g 10 + UInt32.ofNat k <<< 2)) S B hszW
    (fun j hj => by simp [setAt, beq_false_of_ne hj]) hmemW
  have hReadLo : ∀ (addr : UInt32), 0x2C ≤ addr.toNat → addr.toNat + 4 ≤ 0x3B000000 → sms.read32 addr = m.read32 addr := fun addr ha1 ha2 => by
    have hagLo : memAgreeOn m sms 0x2C 0x3B000000 := fun x _ h2 => (hmemW x (Or.inl h2)).symm
    exact (read32_eq_of_memAgreeOn hagLo (c := addr) ha1 ha2 (by omega)).symm
  have hNodeTag : sms.read32 (exprAddr (nodeAt k) + 0) = m.read32 (exprAddr (nodeAt k)) := by
    have hlt := S.f3.arena.expr_valid_lt _ (hsp.nodeValid k hkLe); have hea := exprAddr_toNat _ hlt; have hmax : exprMaxEntries = 20971519 := rfl
    simpa only [UInt32.add_zero] using hReadLo (exprAddr (nodeAt k)) (by omega) (by omega)
  apply wp_localGet; rw [hsl3]
  refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' S_W.f3.arena (hMonoW.1 _ (hsp.nodeValid k hkLe)).1 0 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro stT ⟨hstkT, hgT, hmT⟩; rw [hgT, hmT]; refine ⟨[m.read32 (exprAddr (nodeAt k))], by rw [hstkT, hNodeTag]; rfl, ?_⟩
  apply wp_i32Const; apply wp_i32Ne
  by_cases hlt : k < n
  · rw [hsp.nodeApp k hlt]; refine wp_brIf (fun h => by simp [boolToU32] at h) (fun _ => ?_)
    -- Optional cache lookup when `nodeAt k ≠ nodeAt 0` (always misses by `hsp.interMiss`!)
    let cacheCheck : List Instr := [.localGet 3, .localGet 0, .i32Ne, .ifElse .empty
      [.localGet 3, .call FuncId.r2_ctx_for, .localSet 14, .localGet 3, .localGet 14, .call FuncId.chk_infer_cache_get,
       .localSet 10, .localGet 10, .ifElse .empty [.i32Const 40, .call FuncId.stat_inc, .br 3] []] []]
    have hCacheW : WasmWP allKernelEnv cacheCheck ⟨sloc, setAt g 10 (g 10 + UInt32.ofNat k <<< 2), sms, []⟩
        (fun c stC => c = .normal ∧ stC.stack = [] ∧ stC.globals = setAt g 10 (g 10 + UInt32.ofNat k <<< 2) ∧
          stC.mem = sms ∧ stC.locals 0 = nodeAt 0 ∧ stC.locals 1 = g 10 ∧ stC.locals 2 = g 10 ∧
          stC.locals 3 = nodeAt k ∧ stC.locals 4 = UInt32.ofNat k ∧ stC.locals 10 = 0) := by
      dsimp only [cacheCheck]; apply wp_localGet; apply wp_localGet; rw [hsl3, hsp0]; apply wp_i32Ne
      by_cases hEq0 : nodeAt k = nodeAt 0
      · apply wp_ifElse_false (by simp [hEq0, boolToU32]); apply wp_nil; apply wp_nil
        exact ⟨rfl, rfl, rfl, rfl, hsp0, hsp1, hsp2, hsl3, hsl4, hsp10⟩
      · have hkPos : 0 < k := by cases k with | zero => exact absurd rfl hEq0 | succ _ => omega
        apply wp_ifElse_true (by simp [bne_iff_ne, hEq0, boolToU32])
        apply wp_localGet; rw [hsl3]
        refine wp_call h121 decode_r2_ctx_for (by rfl) (r2_ctx_for_empty_triple (nodeAt k) (by simp [setAt, B.lctxEmpty]) _ rfl) ?_
        rintro stCF ⟨hstkCF, hgCF, hmCF⟩; rw [hgCF, hmCF]; refine ⟨[0], by rw [hstkCF]; rfl, ?_⟩
        apply wp_localSet; apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hsl3]
        have hMissW : sms.read32 (inferCacheSlotAddr (nodeAt k)) ≠ nodeAt k ∨
            sms.read32 (inferCacheSlotAddr (nodeAt k) + 4) ≠ 0 ∨
            cacheEpochValid (setAt g 10 (g 10 + UInt32.ofNat k <<< 2)) (sms.read32 (inferCacheSlotAddr (nodeAt k) + 12)) = false := by
          obtain ⟨hcaLo, hcaHi⟩ := inferCacheSlotAddr_bounds (nodeAt k)
          have h4n : (4 : UInt32).toNat = 4 := rfl; have h12n : (12 : UInt32).toNat = 12 := rfl
          have hce0 := hReadLo (inferCacheSlotAddr (nodeAt k)) (by omega) (by omega)
          have hce4 := hReadLo (inferCacheSlotAddr (nodeAt k) + 4) (by rw [UInt32.toNat_add, h4n, Nat.mod_eq_of_lt (by omega)]; omega)
            (by rw [UInt32.toNat_add, h4n, Nat.mod_eq_of_lt (by omega)]; omega)
          have hce12 := hReadLo (inferCacheSlotAddr (nodeAt k) + 12) (by rw [UInt32.toNat_add, h12n, Nat.mod_eq_of_lt (by omega)]; omega)
            (by rw [UInt32.toNat_add, h12n, Nat.mod_eq_of_lt (by omega)]; omega)
          have hcep : cacheEpochValid (setAt g 10 (g 10 + UInt32.ofNat k <<< 2)) (m.read32 (inferCacheSlotAddr (nodeAt k) + 12)) =
              cacheEpochValid g (m.read32 (inferCacheSlotAddr (nodeAt k) + 12)) := by unfold cacheEpochValid; simp [setAt]
          rw [hce0, hce4, hce12, hcep]; exact hsp.interMiss k hkPos hlt
        refine wp_call h230 decode_chk_infer_cache_get (by rfl) (chk_infer_cache_get_miss_triple hsub (by omega) hMissW _ rfl) ?_
        rintro stCG ⟨hstkCG, hgCG, hmCG⟩; rw [hgCG, hmCG]; refine ⟨[0], by rw [hstkCG]; rfl, ?_⟩
        apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
        apply wp_ifElse_false (by decide); apply wp_nil; apply wp_nil; apply wp_nil
        exact ⟨rfl, rfl, rfl, rfl, by simp [setAt, hsp0], by simp [setAt, hsp1], by simp [setAt, hsp2],
          by simp [setAt, hsl3], by simp [setAt, hsl4], by simp [setAt]⟩
    refine wp_seq (is1 := cacheCheck) (wp_conseq hCacheW ?_)
    rintro c ⟨cloc, cgs, cms, cstks⟩ ⟨rfl, hcstk, hcg, hcm, hc0, hc1, hc2, hc3, hc4, hc10⟩
    dsimp only at hcstk hcg hcm hc0 hc1 hc2 hc3 hc4 hc10; cases hcstk; cases hcg; cases hcm
    -- Push `argAt k` onto Work Stack B at `g 10 + k*4`, advance `g 10 += 4`, `loc 4 += 1`, `loc 3 := nodeAt (k+1)`
    have hspCurNat : (g 10 + UInt32.ofNat k <<< 2).toNat = (g 10).toNat + k * 4 := by rw [UInt32.toNat_add, hkShl, Nat.mod_eq_of_lt (by omega)]
    apply wp_globalGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32GeU
    have hnotGe : ¬((1006632944 : UInt32) ≤ g 10 + UInt32.ofNat k <<< 2) := by
      rw [UInt32.le_iff_toNat_le, hspCurNat]; have : (1006632944 : UInt32).toNat = 1006632944 := rfl; omega
    apply wp_ifElse_false (by simp [hnotGe, boolToU32]); apply wp_nil
    apply wp_globalGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_localGet; rw [hc3]
    refine wp_call h208 decode_chk_expr_b (by rfl) (chk_expr_field_triple' S_W.f3.arena (hMonoW.1 _ (hsp.nodeValid k hkLe)).1 8 ⟨rfl, by decide⟩ _ rfl) ?_
    rintro stB ⟨hstkB, hgB, hmB⟩; rw [hgB, hmB]; refine ⟨[sms.read32 (exprAddr (nodeAt k) + 8)], by rw [hstkB]; rfl, ?_⟩
    apply wp_i32Store0 (by omega); intro mW' hmW'; have hszW' := ByteMem.store32_sizeBytes hmW'
    have hmemW' : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → mW'.read8 x = m.read8 x := fun x hx =>
      (ByteMem.read8_store32_disjoint hmW' (by omega) (by omega)).trans (hmemW x hx)
    apply wp_globalGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Add; apply wp_globalSet
    apply wp_localGet; rw [hc4]; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hc3]
    have hkp1 : UInt32.ofNat k + 1 = UInt32.ofNat (k + 1) := by
      apply u32_eq_of_toNat; rw [UInt32.toNat_add, hkNat]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; rfl
    have hkp1Nat : (UInt32.ofNat (k + 1)).toNat = k + 1 := by change (k + 1) % 2 ^ 32 = k + 1; exact Nat.mod_eq_of_lt (by omega)
    have hspNext : (g 10 + (UInt32.ofNat k <<< (2 : UInt32))) + 4 = g 10 + (UInt32.ofNat (k + 1) <<< (2 : UInt32)) := by
      apply u32_eq_of_toNat; have h4n : (4 : UInt32).toNat = 4 := rfl
      have hkp1Shl : (UInt32.ofNat (k + 1) <<< (2 : UInt32)).toNat = (k + 1) * 4 := by
        rw [UInt32.toNat_shiftLeft, hkp1Nat]; have h2 : (2 : UInt32).toNat % 32 = 2 := (by decide); rw [h2, Nat.shiftLeft_eq]; omega
      rw [UInt32.toNat_add, hspCurNat, h4n, UInt32.toNat_add, hkp1Shl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hgNext : setAt (setAt g 10 (g 10 + (UInt32.ofNat k <<< (2 : UInt32)))) 10 ((g 10 + (UInt32.ofNat k <<< (2 : UInt32))) + 4) =
        setAt g 10 (g 10 + (UInt32.ofNat (k + 1) <<< (2 : UInt32))) := by funext i; by_cases hi : i = 10 <;> simp [setAt, hi, hspNext]
    rw [hgNext]
    obtain ⟨S_W', hMonoW'⟩ := completeState_of_workStackB_mod (g' := setAt g 10 (g 10 + (UInt32.ofNat (k + 1) <<< (2 : UInt32)))) S B (hszW'.trans hszW)
      (fun j hj => by simp [setAt, beq_false_of_ne hj]) hmemW'
    have hfnEq : mW'.read32 (exprAddr (nodeAt k) + 4) = nodeAt (k + 1) := by
      have hltV := S.f3.arena.expr_valid_lt _ (hsp.nodeValid k hkLe); have hea := exprAddr_toNat _ hltV; have hmax : exprMaxEntries = 20971519 := rfl
      have h4n : (4 : UInt32).toNat = 4 := rfl; have hagLo : memAgreeOn m mW' 0x2C 0x3B000000 := fun x _ h2 => (hmemW' x (Or.inl h2)).symm
      rw [(read32_eq_of_memAgreeOn hagLo (c := exprAddr (nodeAt k) + 4) (by rw [UInt32.toNat_add, hea, h4n, Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [UInt32.toNat_add, hea, h4n, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, hea, h4n, Nat.mod_eq_of_lt (by omega)]; omega)).symm]
      exact (hsp.nodeStep k hlt).symm
    refine wp_call h207 decode_chk_expr_a (by rfl) (chk_expr_field_triple' S_W'.f3.arena (hMonoW'.1 _ (hsp.nodeValid k hkLe)).1 4 ⟨rfl, by decide⟩ _ rfl) ?_
    rintro stA ⟨hstkA, hgA, hmA⟩; rw [hgA, hmA]; refine ⟨[nodeAt (k + 1)], by rw [hstkA, hfnEq]; rfl, ?_⟩
    apply wp_localSet; apply wp_br
    refine ⟨⟨rfl, by simp [setAt, hc0], by simp [setAt, hc1], by simp [setAt, hc2], by simp [setAt, hc10],
      hszW'.trans hszW, hmemW', k + 1, by omega, by simp [setAt],
      by simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hkp1], rfl⟩, ?_⟩
    simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hkp1, hkp1Nat, hsl4, hkNat] at hspMeas ⊢; omega
  · -- Exited spine loop (`k = n`, `nodeAt n` has tag ≠ 4)!
    have hkeq : k = n := by omega
    subst hkeq
    refine wp_brIf (fun _ => ?_) (fun h => by rw [show (m.read32 (exprAddr (nodeAt k)) != 4) = true by rw [bne_iff_ne]; exact hsp.headNotApp] at h; simp [boolToU32] at h)
    -- 2. In-place Work Stack B reversal if `n > 1`
    let revIf : List Instr := [.localGet 4, .i32Const 1, .i32GtU, .ifElse .empty
      [.localGet 2, .localSet 7, .globalGet 10, .i32Const 4, .i32Sub, .localSet 8,
       .block .empty [.loop .empty [
         .localGet 7, .localGet 8, .i32GeU, .brIf 1, .localGet 7, .i32Load 2 0, .localSet 9,
         .localGet 7, .localGet 8, .i32Load 2 0, .i32Store 2 0, .localGet 8, .localGet 9, .i32Store 2 0,
         .localGet 7, .i32Const 4, .i32Add, .localSet 7, .localGet 8, .i32Const 4, .i32Sub, .localSet 8, .br 0]]] []]
    have hRev : WasmWP allKernelEnv revIf ⟨sloc, setAt g 10 (g 10 + UInt32.ofNat k <<< 2), sms, []⟩
        (fun c stR => c = .normal ∧ stR.stack = [] ∧ stR.globals = setAt g 10 (g 10 + UInt32.ofNat k <<< 2) ∧
          stR.mem.sizeBytes = m.sizeBytes ∧
          (∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → stR.mem.read8 x = m.read8 x) ∧
          stR.locals 0 = nodeAt 0 ∧ stR.locals 1 = g 10 ∧ stR.locals 2 = g 10 ∧
          stR.locals 3 = nodeAt k ∧ stR.locals 4 = UInt32.ofNat k ∧ stR.locals 10 = 0) := by
      dsimp only [revIf]; apply wp_localGet; rw [hsl4]; apply wp_i32Const; apply wp_i32GtU
      by_cases hgt1 : 1 < k
      · have hgtT : ((1 : UInt32) < UInt32.ofNat k) := by rw [UInt32.lt_iff_toNat_lt, hkNat]; have : (1 : UInt32).toNat = 1 := rfl; omega
        apply wp_ifElse_true (by simp [hgtT, boolToU32])
        refine wp_conseq (workStackB_reverse_wp hgt1 (by omega) hSpLo hSpHi hsp2 (by simp [setAt])) ?_
        rintro c stR ⟨rfl, hst, hgR, hszR, hmemR, hlocR⟩; apply wp_nil
        exact ⟨rfl, hst, hgR, hszR.trans hszW, fun x hx => (hmemR x hx).trans (hmemW x hx),
          (hlocR 0 (by decide) (by decide) (by decide)).trans hsp0, (hlocR 1 (by decide) (by decide) (by decide)).trans hsp1,
          (hlocR 2 (by decide) (by decide) (by decide)).trans hsp2, (hlocR 3 (by decide) (by decide) (by decide)).trans hsl3,
          (hlocR 4 (by decide) (by decide) (by decide)).trans hsl4, (hlocR 10 (by decide) (by decide) (by decide)).trans hsp10⟩
      · have hgtF : ¬((1 : UInt32) < UInt32.ofNat k) := by rw [UInt32.lt_iff_toNat_lt, hkNat]; have : (1 : UInt32).toNat = 1 := rfl; omega
        apply wp_ifElse_false (by simp [hgtF, boolToU32]); apply wp_nil; apply wp_nil
        exact ⟨rfl, rfl, rfl, hszW, hmemW, hsp0, hsp1, hsp2, hsl3, hsl4, hsp10⟩
    refine wp_seq (is1 := revIf) (wp_conseq hRev ?_)
    rintro c ⟨rloc, rgs, rms, rstks⟩ ⟨rfl, hrstk, hrg, hszR, hmemR, hr0, hr1, hr2, hr3, hr4, hr10⟩
    dsimp only at hrstk hrg hszR hmemR hr0 hr1 hr2 hr3 hr4 hr10; cases hrstk; cases hrg
    -- 3. Infer head type `$infer_type(nodeAt n)`
    apply wp_localGet; rw [hr10]; apply wp_i32Eqz; apply wp_ifElse_true (by decide)
    obtain ⟨bodyI, hdecI, hTrFn⟩ := hHead rms hszR hmemR
    apply wp_localGet; rw [hr3]
    refine wp_call h244 hdecI (by rfl) (hTrFn _ rfl) ?_
    rintro st1 ⟨fnTy, hfnTy0, hstk1, hInv0⟩; refine ⟨[fnTy], by rw [hstk1]; rfl, ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
    apply wp_ifElse_false (by simp [beq_false_of_ne hfnTy0, boolToU32]); apply wp_nil
    apply wp_globalGet; apply wp_localSet; apply wp_nil
    apply wp_i32Const; apply wp_localSet; apply wp_i32Const; apply wp_localSet
    -- 4. Argument-checking loop (`i = 0 .. n`)
    let argInv : StatePred := fun stA =>
      stA.stack = [] ∧ stA.locals 0 = nodeAt 0 ∧ stA.locals 1 = g 10 ∧ stA.locals 2 = g 10 ∧ stA.locals 4 = UInt32.ofNat k ∧
      ∃ i ≤ k, ∃ start ≤ i, stA.locals 5 = UInt32.ofNat i ∧ stA.locals 6 = UInt32.ofNat start ∧
        InvI i start (stA.locals 10) stA.globals stA.mem
    refine wp_loop argInv (fun stA => k - (stA.locals 5).toNat)
      ⟨rfl, by simp [setAt, hr0], by simp [setAt, hr1], by simp [setAt, hr2], by simp [setAt, hr4],
       0, Nat.zero_le k, 0, Nat.le_refl 0, by simp [setAt], by simp [setAt], by simpa [setAt] using hInv0⟩ ?_
    intro _ sa ⟨⟨hastk, hal0, hal1, hal2, hal4, i, hiLe, start, hstLe, hal5, hal6, hInvI⟩, haMeas⟩
    rcases sa with ⟨aloc, ags, ams, astks⟩; dsimp only at hastk hal0 hal1 hal2 hal4 hal5 hal6 hInvI haMeas; cases hastk
    have hiNat : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
    have hstNat : (UInt32.ofNat start).toNat = start := by change start % 2 ^ 32 = start; exact Nat.mod_eq_of_lt (by omega)
    unfold chkInferAppArgLoopBody
    apply wp_localGet; apply wp_localGet; rw [hal5, hal4]; apply wp_i32GeU
    by_cases hilt : i < k
    · have hgeF : (boolToU32 (decide (UInt32.ofNat k ≤ UInt32.ofNat i)) != 0) = false := by
        have : ¬(UInt32.ofNat k ≤ UInt32.ofNat i) := by rw [UInt32.le_iff_toNat_le, hkNat, hiNat]; omega
        simp [this, boolToU32]
      apply wp_ifElse_false hgeF; apply wp_nil
      obtain ⟨AI, _, hcurV, hTag6, hTagNe6⟩ := hLoop.2 i hilt start hstLe (aloc 10) ags ams hInvI
      apply wp_localGet
      refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' AI hcurV 0 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stT1 ⟨hstkT1, hgT1, hmT1⟩; rw [hgT1, hmT1]; refine ⟨[ams.read32 (exprAddr (aloc 10) + 0)], by rw [hstkT1]; rfl, ?_⟩
      apply wp_i32Const; apply wp_i32Ne
      have hAfterPiRun := fun (start' : Nat) (piTy : UInt32) (gP : Nat → UInt32) (mP : ByteMem) (locP : Nat → UInt32) (hst' : start' ≤ i) hAP hp0 hp1 hp2 hp4 hp5 hp6 hp10 =>
        wp_conseq (Q2 := fun c s' => match c with | .br 0 => argInv s' ∧ k - (s'.locals 5).toNat < k - i | _ => False)
          (app_after_pi_wp (AI := AI) (InvI := InvI) (piTy := piTy) (gP := gP) (mP := mP) (locP := locP)
            hnLt hilt hst' hSpLo hSpHi hAP hp0 hp1 hp2 hp4 hp5 hp6 hp10)
          (by rintro c s' h; cases c with
              | br m => cases m with
                | zero => exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1, i + 1, by omega, start', by omega,
                    h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1, h.1.2.2.2.2.2.2.2⟩, h.2⟩
                | succ _ => cases h
              | normal | ret => cases h)
      by_cases hT6 : ams.read32 (exprAddr (aloc 10)) = 6
      · apply wp_ifElse_false (by rw [show ams.read32 (exprAddr (aloc 10) + 0) = 6 by simpa using hT6]; decide); apply wp_nil
        obtain ⟨hst', hAP⟩ := hTag6 hT6
        refine wp_conseq (hAfterPiRun start (aloc 10) ags ams aloc hst' hAP hal0 hal1 hal2 hal4 hal5 hal6 rfl) ?_
        rintro c s' h; cases c with
        | br m => cases m with | zero => exact ⟨h.1, by rw [← haMeas, hal5, hiNat]; exact h.2⟩ | succ _ => cases h
        | normal | ret => cases h
      · have hne6 : ams.read32 (exprAddr (aloc 10) + 0) ≠ 6 := by simpa using hT6
        apply wp_ifElse_true (by rw [show (ams.read32 (exprAddr (aloc 10) + 0) != 6) = true by rw [bne_iff_ne]; exact hne6]; decide)
        apply wp_localGet; apply wp_localGet; rw [hal5, hal6]; apply wp_i32GtU
        obtain ⟨hEqS, hLtS⟩ := hTagNe6 hT6
        have hAfterWhnf : ∀ (stW : ByteState) (piTy : UInt32) (locW : Nat → UInt32),
            stW.stack = [piTy] →
            (i ≤ i ∧ ∃ AP : ArenaValid stW.mem stW.globals env [], ArenaMono AI AP ∧ AP.exprValid piTy ∧
              stW.mem.read32 (exprAddr piTy) = 6 ∧ stW.globals 41 = 0 ∧
              let argE := stW.mem.read32 (g 10 + UInt32.ofNat i <<< 2); let domE := stW.mem.read32 (exprAddr piTy + 8)
              AP.exprValid argE ∧ stW.mem.read32 (exprAddr argE) ≠ 4 ∧ stW.mem.read32 (exprAddr argE) ≠ 5 ∧
              ∃ bodyI : FuncBody, Decode.decodeBody rawBody_infer_type = some bodyI ∧
              WasmTriple allKernelEnv (fun st => st = ⟨initLocals [argE], stW.globals, stW.mem, []⟩) bodyI.instrs
                (FuncPost (fun st2 => ∃ argTy : UInt32, argTy ≠ 0 ∧ st2.stack = [argTy] ∧
                  ∃ bodyDom : FuncBody, allKernelEnv FuncId.chk_app_check_dom = some { numParams := 5, numResults := 1, rawBytes := spec_233.rawBytes } ∧
                  Decode.decodeBody spec_233.rawBytes = some bodyDom ∧
                  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [argTy, domE, g 10, UInt32.ofNat i, UInt32.ofNat i], st2.globals, st2.mem, []⟩)
                    bodyDom.instrs
                    (FuncPost (fun st3 => ∃ ok : UInt32, ok ≠ 0 ∧ st3.stack = [ok] ∧
                      ∃ A3 : ArenaValid st3.mem st3.globals env [], ArenaMono AP A3 ∧
                      InvI (i + 1) i (st3.mem.read32 (exprAddr piTy + 12)) st3.globals st3.mem))))) →
            locW 0 = nodeAt 0 → locW 1 = g 10 → locW 2 = g 10 → locW 4 = UInt32.ofNat k →
            locW 5 = UInt32.ofNat i → locW 6 = UInt32.ofNat i →
            WasmWP allKernelEnv
              ([.localSet 10, .localGet 10, .call FuncId.chk_expr_tag, .i32Const 6, .i32Ne,
                .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 4, .localGet 0, .localGet 10, .call FuncId.set_error, .i32Const 0, .ret] []])
              ⟨locW, stW.globals, stW.mem, [piTy]⟩
              (fun c stP => c = .normal ∧ stP = ⟨setAt locW 10 piTy, stW.globals, stW.mem, []⟩) := by
          intro stW piTy locW _ ⟨_, AP, _, hpiV, hpiTag, _⟩ _ _ _ _ _ _
          apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' AP hpiV 0 ⟨rfl, by decide⟩ _ rfl) ?_
          rintro stTW ⟨hstkTW, hgTW, hmTW⟩; rw [hgTW, hmTW]
          refine ⟨[6], by rw [hstkTW, show stW.mem.read32 (exprAddr piTy + 0) = 6 by simpa using hpiTag]; rfl, ?_⟩
          apply wp_i32Const; apply wp_i32Ne; apply wp_ifElse_false (by decide); apply wp_nil; apply wp_nil; exact ⟨rfl, rfl⟩
        by_cases hstEq : start = i
        · have hgtF : ¬(UInt32.ofNat start < UInt32.ofNat i) := by rw [UInt32.lt_iff_toNat_lt, hstNat, hiNat]; omega
          apply wp_ifElse_false (by simp [hgtF, boolToU32]); apply wp_nil
          apply wp_localGet
          refine wp_call h185 decode_whnf (by rfl) (hEqS hstEq _ rfl) ?_
          rintro stW ⟨piTy, hstkW, hAPW⟩; refine ⟨[piTy], by rw [hstkW]; rfl, ?_⟩
          have hlocW6 : aloc 6 = UInt32.ofNat i := by rw [hal6, hstEq]
          dsimp only [List.append]
          refine wp_conseq (hAfterWhnf stW piTy aloc hstkW hAPW hal0 hal1 hal2 hal4 hal5 hlocW6) ?_
          rintro c _ ⟨rfl, rfl⟩
          refine wp_conseq (hAfterPiRun i piTy stW.globals stW.mem (setAt aloc 10 piTy) (Nat.le_refl i) hAPW.2
            (by simp [setAt, hal0]) (by simp [setAt, hal1]) (by simp [setAt, hal2]) (by simp [setAt, hal4])
            (by simp [setAt, hal5]) (by simp [setAt, hlocW6]) (by simp [setAt])) ?_
          rintro c s' h; cases c with
        | br m => cases m with | zero => exact ⟨h.1, by rw [← haMeas, hal5, hiNat]; exact h.2⟩ | succ _ => cases h
        | normal | ret => cases h
        · have hstLt : start < i := by omega
          have hgtT : (UInt32.ofNat start < UInt32.ofNat i) := by rw [UInt32.lt_iff_toNat_lt, hstNat, hiNat]; omega
          apply wp_ifElse_true (by simp [hgtT, boolToU32])
          obtain ⟨bodyInst, h132, hdecInst, hTrInst⟩ := hLtS hstLt
          have hsubEq : UInt32.ofNat i - UInt32.ofNat start = UInt32.ofNat (i - start) := by
            apply u32_eq_of_toNat; rw [UInt32.toNat_sub, hiNat, hstNat]
            change (2 ^ 32 - start + i) % 2 ^ 32 = (i - start) % 2 ^ 32; omega
          apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
          apply wp_localGet; apply wp_localGet; apply wp_i32Sub; apply wp_i32Const
          rw [hal2, hal6, hal5, h2s, hsubEq]
          refine wp_call h132 hdecInst (by rfl) (hTrInst _ rfl) ?_
          rintro stR ⟨instTy, hstkR, hWhnfTr⟩; refine ⟨[instTy], by rw [hstkR]; rfl, ?_⟩
          apply wp_localSet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hal5]
          apply wp_localSet; apply wp_nil
          apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          refine wp_call h185 decode_whnf (by rfl) (hWhnfTr _ rfl) ?_
          rintro stW ⟨piTy, hstkW, hAPW⟩; refine ⟨[piTy], by rw [hstkW]; rfl, ?_⟩
          dsimp only [List.append]
          refine wp_conseq (hAfterWhnf stW piTy (setAt (setAt aloc 10 instTy) 6 (UInt32.ofNat i)) hstkW hAPW
            (by simp [setAt, hal0]) (by simp [setAt, hal1]) (by simp [setAt, hal2]) (by simp [setAt, hal4])
            (by simp [setAt, hal5]) (by simp [setAt])) ?_
          rintro c _ ⟨rfl, rfl⟩
          refine wp_conseq (hAfterPiRun i piTy stW.globals stW.mem (setAt (setAt (setAt aloc 10 instTy) 6 (UInt32.ofNat i)) 10 piTy)
            (Nat.le_refl i) hAPW.2 (by simp [setAt, hal0]) (by simp [setAt, hal1]) (by simp [setAt, hal2])
            (by simp [setAt, hal4]) (by simp [setAt, hal5]) (by simp [setAt]) (by simp [setAt])) ?_
          rintro c s' h; cases c with
        | br m => cases m with | zero => exact ⟨h.1, by rw [← haMeas, hal5, hiNat]; exact h.2⟩ | succ _ => cases h
        | normal | ret => cases h
    · -- Loop exit (`i = n`): optional final `$r2_inst_rev_closed`, restore `g 10`, cache-put, return!
      have hieq : i = k := by omega
      subst hieq
      apply wp_ifElse_true (by simp [boolToU32])
      obtain ⟨hLtEnd, hEqEnd⟩ := hLoop.1 start (aloc 10) ags ams hstLe hInvI
      apply wp_localGet; apply wp_localGet; rw [hal4, hal6]; apply wp_i32GtU
      by_cases hstLt : start < i
      · have hgtT : (UInt32.ofNat start < UInt32.ofNat i) := by rw [UInt32.lt_iff_toNat_lt, hstNat, hiNat]; omega
        apply wp_ifElse_true (by simp [hgtT, boolToU32])
        obtain ⟨bodyInst, h132, hdecInst, hTrInst⟩ := hLtEnd hstLt
        have hsubEq : UInt32.ofNat i - UInt32.ofNat start = UInt32.ofNat (i - start) := by
          apply u32_eq_of_toNat; rw [UInt32.toNat_sub, hiNat, hstNat]
          change (2 ^ 32 - start + i) % 2 ^ 32 = (i - start) % 2 ^ 32; omega
        apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
        apply wp_localGet; apply wp_localGet; apply wp_i32Sub; apply wp_i32Const
        rw [hal2, hal6, hal4, h2s, hsubEq]
        refine wp_call h132 hdecInst (by rfl) (hTrInst _ rfl) ?_
        rintro st4 ⟨resTy, hres0, hstk4, B2, hS2⟩; refine ⟨[resTy], by rw [hstk4]; rfl, ?_⟩
        apply wp_localSet; apply wp_nil
        refine wp_seq (is1 := [.localGet 2, .globalSet 10, .localGet 0, .call FuncId.r2_ctx_for, .localSet 14,
          .localGet 0, .localGet 14, .localGet 10, .call FuncId.chk_infer_cache_put, .globalGet 10, .localGet 1, .i32Eq, .ifElse .empty [.localGet 10, .ret] []])
          (wp_conseq (app_tail_return_wp S hres0 B2 hS2
            (by simp [setAt, hal0]) (by simp [setAt, hal1]) (by simp [setAt, hal2]) (by simp [setAt])) ?_)
        rintro c st' ⟨rfl, hPost⟩; exact ⟨Or.inr trivial, hPost⟩
      · have hstEq : start = i := by omega
        have hgtF : ¬(UInt32.ofNat start < UInt32.ofNat i) := by rw [UInt32.lt_iff_toNat_lt, hstNat, hiNat]; omega
        apply wp_ifElse_false (by simp [hgtF, boolToU32]); apply wp_nil
        obtain ⟨hcur0, B2, hS2⟩ := hEqEnd hstEq
        refine wp_seq (is1 := [.localGet 2, .globalSet 10, .localGet 0, .call FuncId.r2_ctx_for, .localSet 14,
          .localGet 0, .localGet 14, .localGet 10, .call FuncId.chk_infer_cache_put, .globalGet 10, .localGet 1, .i32Eq, .ifElse .empty [.localGet 10, .ret] []])
          (wp_conseq (app_tail_return_wp S hcur0 B2 hS2 hal0 hal1 hal2 rfl) ?_)
        rintro c st' ⟨rfl, hPost⟩; exact ⟨Or.inr trivial, hPost⟩

end Proofs.Completeness
