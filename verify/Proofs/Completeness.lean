import Proofs.Completeness.DeclComplete
import Proofs.Completeness.QuotProjInduct
import Proofs.Completeness.NdjsonComplete
import Proofs.Completeness.AuditDischarge

/-!
  `Proofs.Completeness` — Completeness v1, Wave 24 `C2`, Wave 25 `ArenaMono`, and Wave 26
  Size-Indexed `C1` + Real-Bytecode Cache-Miss `$infer_type` Discharges on `Generated.All.allKernelEnv`
  (`FVar`, `Sort`, `Const`, `MData`, `App`, `Lam`/`ForallE`).
-/
namespace Proofs.Completeness
open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2 Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc Proofs.InitValid Proofs.KernelWitness

-- 1. Cache-Miss `$infer_type` Prefix + Dispatch + Epilogue Combinator

theorem infer_type_miss_dispatch_mono
    {envM : ModuleEnv} (hsub : SubVerticalNonTyping envM)
    {m g env l1 e1 l2 e2 dRem} (S : CompleteState m g env) (B : ArenaBudget m g l1 e1 dRem)
    {e : UInt32} (heV : S.f3.arena.exprValid e) (htagGe2 : 2 ≤ (m.read32 (exprAddr e)).toNat)
    (hMiss : m.read32 (inferCacheSlotAddr e) ≠ e ∨ m.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨ cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = false)
    (hDisp : ∀ (m1 : ByteMem) (_B1 : ArenaBudget m1 g l1 e1 dRem) (S1 : CompleteState m1 g env) (litNatB litStrB projB : List Instr),
        ArenaMono S.f3.arena S1.f3.arena → m1.sizeBytes = m.sizeBytes → memAgreeOn m m1 0x2C 0x62800000 →
        let loc := setAt (setAt (setAt (setAt (setAt (setAt (setAt (setAt (initLocals [e]) 2 (m.read32 (exprAddr e)))
          1 0) 3 0) 4 (m.read32 (exprAddr e + 4))) 5 (m.read32 (exprAddr e + 8)))
          6 (m.read32 (exprAddr e + 12))) 7 (m.read32 (exprAddr e + 16))) 3 0
        WasmWP envM (inferTypeDispatch inferTypeAppBranch inferTypeLamBranch inferTypePiBranch inferTypeLetBranch litNatB litStrB projB) ⟨loc, g, m1, []⟩
          (fun c st' =>
            (c = .ret ∧ ∃ ty : UInt32, ty ≠ 0 ∧ st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
              ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S1.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid ty ∧ Spec.HasType env [] (S.f3.arena.denoteExpr e) (S2.f3.arena.denoteExpr ty)) ∨
            (c = .br 0 ∧ st'.locals 0 = e ∧ st'.locals 1 = 0 ∧ st'.stack = [] ∧ let ty := st'.locals 3
              ty ≠ 0 ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
              ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S1.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid ty ∧ Spec.HasType env [] (S.f3.arena.denoteExpr e) (S2.f3.arena.denoteExpr ty)))) :
    ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
      WasmTriple envM (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => ∃ ty : UInt32, ty ≠ 0 ∧ st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid ty ∧ Spec.HasType env [] (S.f3.arena.denoteExpr e) (S2.f3.arena.denoteExpr ty))) := by
  have h7 : envM FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } := hsub.get (by decide) rfl
  have h117 : envM FuncId.r2_ctx_get = some { numParams := 0, numResults := 1, rawBytes := rawBody_r2_ctx_get } := hsub.get (by decide) rfl
  have h121 : envM FuncId.r2_ctx_for = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_ctx_for } := hsub.get (by decide) rfl
  have h206 : envM FuncId.chk_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := hsub.get (by decide) rfl
  have h207 : envM FuncId.chk_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a } := hsub.get (by decide) rfl
  have h208 : envM FuncId.chk_expr_b = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_b } := hsub.get (by decide) rfl
  have h209 : envM FuncId.chk_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_c } := hsub.get (by decide) rfl
  have h210 : envM FuncId.chk_expr_d = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_d } := hsub.get (by decide) rfl
  have h230 : envM FuncId.chk_infer_cache_get = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_infer_cache_get } := hsub.get (by decide) rfl
  have h231 : envM FuncId.chk_infer_cache_put = some { numParams := 3, numResults := 0, rawBytes := rawBody_chk_infer_cache_put } := hsub.get (by decide) rfl
  obtain ⟨litNatB, litStrB, projB, hdec⟩ := decode_infer_type_f3; refine ⟨_, hdec, ?_⟩
  rintro _ rfl; unfold inferTypePrefix FuncPost; simp only [List.cons_append, List.nil_append]
  apply wp_localGet; wasm_norm; apply wp_i32Eqz; apply wp_ifElse_false (by rw [beq_false_of_ne (S.f3.arena.expr_valid_ne0 e heV)]; rfl); apply wp_nil
  apply wp_i32Const; refine wp_call h7 decode_stat_inc (by rfl) (stat_inc_low_triple 36 (by decide) S.f3.arena.mem_size _ rfl) ?_
  rintro st1 ⟨_, hg1, hsz1, hag1⟩; refine ⟨[], by simp [takeResults], ?_⟩; rw [hg1]
  obtain ⟨B1, S1, hMono1⟩ := completeState_of_stat_write S B hsz1 hag1
  have heV1 := (hMono1.1 e heV).1; have hlt := S.f3.arena.expr_valid_lt e heV; have hea := exprAddr_toNat e hlt; have hmax : exprMaxEntries = 20971519 := rfl
  have hfEq : ∀ off : UInt32, off.toNat ≤ 16 → st1.mem.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := fun off hoff =>
    (read32_eq_of_memAgreeOn hag1 (c := exprAddr e + off) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
  have htag1 : st1.mem.read32 (exprAddr e + 0) = m.read32 (exprAddr e) := by simpa using hfEq 0 (by decide)
  apply wp_localGet; wasm_norm; refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' S1.f3.arena heV1 0 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro st2 ⟨hstk2, hg2, hm2⟩; refine ⟨[st1.mem.read32 (exprAddr e + 0)], by simp [hstk2, takeResults], ?_⟩; rw [hg2, hm2, htag1]
  apply wp_localSet; apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32LeU
  apply wp_ifElse_false (by have : ¬(m.read32 (exprAddr e) ≤ 1) := by rw [UInt32.le_iff_toNat_le]; have : (1 : UInt32).toNat = 1 := rfl; omega
                            simp [this, boolToU32]); apply wp_nil; apply wp_localGet; wasm_norm
  refine wp_call h121 decode_r2_ctx_for (by rfl) (r2_ctx_for_empty_triple e B1.lctxEmpty _ rfl) ?_
  rintro st3 ⟨hstk3, hg3, hm3⟩; refine ⟨[0], by simp [hstk3, takeResults], ?_⟩; rw [hg3, hm3]
  apply wp_localSet; apply wp_localGet; apply wp_localGet; wasm_norm; obtain ⟨hcaLo, hcaHi⟩ := inferCacheSlotAddr_bounds e
  have hce : ∀ off : UInt32, off.toNat ≤ 12 → st1.mem.read32 (inferCacheSlotAddr e + off) = m.read32 (inferCacheSlotAddr e + off) := fun off hoff =>
    (read32_eq_of_memAgreeOn hag1 (c := inferCacheSlotAddr e + off) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
  have hMiss1 : st1.mem.read32 (inferCacheSlotAddr e) ≠ e ∨ st1.mem.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨ cacheEpochValid g (st1.mem.read32 (inferCacheSlotAddr e + 12)) = false := by
    have h0 : st1.mem.read32 (inferCacheSlotAddr e) = m.read32 (inferCacheSlotAddr e) := by simpa using hce 0 (by decide)
    rw [h0, hce 4 (by decide), hce 12 (by decide)]; exact hMiss
  refine wp_call h230 decode_chk_infer_cache_get (by rfl) (chk_infer_cache_get_miss_triple hsub S1.f3.arena.mem_size hMiss1 _ rfl) ?_
  rintro st4 ⟨hstk4, hg4, hm4⟩; refine ⟨[0], by simp [hstk4, takeResults], ?_⟩; rw [hg4, hm4]; apply wp_localSet; apply wp_localGet; wasm_norm; apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet; wasm_norm; refine wp_call h207 decode_chk_expr_a (by rfl) (chk_expr_field_triple' S1.f3.arena heV1 4 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro stA ⟨hstkA, hgA, hmA⟩; refine ⟨[st1.mem.read32 (exprAddr e + 4)], by simp [hstkA, takeResults], ?_⟩; rw [hgA, hmA, hfEq 4 (by decide)]; apply wp_localSet
  apply wp_localGet; wasm_norm; refine wp_call h208 decode_chk_expr_b (by rfl) (chk_expr_field_triple' S1.f3.arena heV1 8 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro stB ⟨hstkB, hgB, hmB⟩; refine ⟨[st1.mem.read32 (exprAddr e + 8)], by simp [hstkB, takeResults], ?_⟩; rw [hgB, hmB, hfEq 8 (by decide)]; apply wp_localSet
  apply wp_localGet; wasm_norm; refine wp_call h209 decode_chk_expr_c (by rfl) (chk_expr_field_triple' S1.f3.arena heV1 12 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro stC ⟨hstkC, hgC, hmC⟩; refine ⟨[st1.mem.read32 (exprAddr e + 12)], by simp [hstkC, takeResults], ?_⟩; rw [hgC, hmC, hfEq 12 (by decide)]; apply wp_localSet
  apply wp_localGet; wasm_norm; refine wp_call h210 decode_chk_expr_d (by rfl) (chk_expr_field_triple' S1.f3.arena heV1 16 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro stD ⟨hstkD, hgD, hmD⟩; refine ⟨[st1.mem.read32 (exprAddr e + 16)], by simp [hstkD, takeResults], ?_⟩; rw [hgD, hmD, hfEq 16 (by decide)]; apply wp_localSet; apply wp_i32Const; apply wp_localSet; apply wp_block
  refine wp_conseq (hDisp st1.mem B1 S1 litNatB litStrB projB hMono1 hsz1 hag1) ?_
  rintro c ⟨loc', g', m', stk'⟩ (⟨rfl, ty, hty0, hstk', B2, S2, hMono2, htyV2, hTyp2⟩ | ⟨rfl, hl0, hl1, hstk', hty0, B2, S2, hMono2, htyV2, hTyp2⟩)
  · exact ⟨Or.inr rfl, ty, hty0, hstk', B2, S2, hMono1.trans hMono2, htyV2, hTyp2⟩
  · dsimp only at hl0 hl1 hstk' hty0 B2 S2 hMono2 htyV2 hTyp2; subst hstk'; unfold inferTypeEpilogue
    apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_localGet; rw [hl1]; apply wp_i32Eqz
    refine wp_call h117 decode_r2_ctx_get (by rfl) (r2_ctx_get_empty_triple B2.lctxEmpty _ rfl) ?_
    rintro stG ⟨hstkG, hgG, hmG⟩; refine ⟨[0], by simp [hstkG, takeResults], ?_⟩; rw [hgG, hmG]
    apply wp_localGet; rw [hl1]; apply wp_i32Eq; apply wp_i32Or; apply wp_i32And; apply wp_ifElse_true (by simp [bne_iff_ne, hty0, boolToU32]); apply wp_localGet; apply wp_localGet; apply wp_localGet; rw [hl0, hl1]
    have hMono12 := hMono1.trans hMono2; obtain ⟨heV2, heD2⟩ := hMono12.1 e heV
    refine wp_call h231 decode_chk_infer_cache_put (by rfl) (chk_infer_cache_put_triple hsub S2 B2 heV2 htyV2 (by rw [heD2]; exact hTyp2) _ rfl) ?_
    rintro stP ⟨_, hgP, B3, S3, hMono3⟩; refine ⟨[], by simp [takeResults], ?_⟩; rw [hgP]; apply wp_nil; apply wp_localGet; apply wp_nil
    obtain ⟨htyV3, htyD3⟩ := hMono3.1 _ htyV2; exact ⟨Or.inl rfl, loc' 3, hty0, rfl, B3, S3, hMono12.trans hMono3, htyV3, by rw [htyD3]; exact hTyp2⟩

-- 2. Zero-Contract `FVar` (`tag = 1`) Discharge on `allKernelEnv`
theorem inferTypeComplete_fvar_allKernelEnv
    {m g env lctx} (A : ArenaValid m g env lctx) {e : UInt32} {fid : VName}
    (heV : A.exprValid e) (heD : A.denoteExpr e = .fvar fid) (hfidNe0 : fid ≠ 0) (hfidLe : fid ≤ g 6) :
    ∃ ty : UInt32, ty ≠ 0 ∧ ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [ty] ∧ st'.globals = g ∧ st'.mem.sizeBytes = m.sizeBytes ∧
          memAgreeOn m st'.mem 0x2C 0x62800000 ∧ A.exprValid ty ∧ Spec.HasType env lctx (.fvar fid) (A.denoteExpr ty))) := by
  have h7 : allKernelEnv FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } := subVertical_allKernelEnv.get (by decide) rfl
  have h18 : allKernelEnv FuncId.lctx_get_type = some { numParams := 1, numResults := 1, rawBytes := rawBody_lctx_get_type } := subVertical_allKernelEnv.get (by decide) rfl
  have h206 : allKernelEnv FuncId.chk_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := subVertical_allKernelEnv.get (by decide) rfl
  have h207 : allKernelEnv FuncId.chk_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a } := subVertical_allKernelEnv.get (by decide) rfl
  have hspec := A.expr_node_spec e heV; rw [heD] at hspec; obtain ⟨htag, hfidEq⟩ := hspec
  obtain ⟨ld, hfind, htyV, htyD⟩ := A.lctx_sound fid hfidNe0 hfidLe; obtain ⟨litNatB, litStrB, projB, hdec⟩ := decode_infer_type_f3
  refine ⟨m.read32 (lctxAddr fid), A.expr_valid_ne0 _ htyV, _, hdec, ?_⟩
  rintro _ rfl; unfold inferTypePrefix FuncPost; simp only [List.cons_append, List.nil_append]
  have hlt := A.expr_valid_lt e heV; have hea := exprAddr_toNat e hlt; have hmax : exprMaxEntries = 20971519 := rfl; have h4n : (4 : UInt32).toNat = 4 := rfl
  apply wp_localGet; wasm_norm; apply wp_i32Eqz; apply wp_ifElse_false (by rw [beq_false_of_ne (A.expr_valid_ne0 e heV)]; rfl); apply wp_nil
  apply wp_i32Const; refine wp_call h7 decode_stat_inc (by rfl) (stat_inc_low_triple 36 (by decide) A.mem_size _ rfl) ?_
  rintro st1 ⟨_, hg1, hsz1, hag1⟩; refine ⟨[], by simp [takeResults], ?_⟩; rw [hg1]
  let hA1 : ArenaValid st1.mem g env lctx := A.preserveDisjoint hsz1 (fun x h1 h2 => hag1 x h1 (by omega)) (fun x h1 h2 => hag1 x (by omega) (by omega)) (fun x h1 h2 => hag1 x (by omega) h2) (fun s hs => by
    have hce : ∀ off : UInt32, off.toNat ≤ 12 → st1.mem.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) = m.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) := fun off hoff => by
      have hca : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]; have h4 : (4 : UInt32).toNat % 32 = 4 := (by decide); have h36 : (0x36000000 : UInt32).toNat = 0x36000000 := (by decide); rw [h4, h36, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
      exact (read32_eq_of_memAgreeOn hag1 (c := (0x36000000 : UInt32) + (s <<< 4) + off) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
    dsimp only; have h0 : st1.mem.read32 ((0x36000000 : UInt32) + (s <<< 4)) = m.read32 ((0x36000000 : UInt32) + (s <<< 4)) := by simpa using hce 0 (by decide)
    rw [h0, hce 4 (by decide), hce 8 (by decide), hce 12 (by decide)]; intro heV' hep hlk hfl hty0
    rw [r2CtxForKey_eq_of_memAgreeOn (A.expr_valid_lt _ heV') A.lctx_sp_bound (fun x h1 h2 => hag1 x h1 (by omega)) (fun x h1 h2 => hag1 x (by omega) (by omega))] at hlk; exact A.infer_cache_sound s hs heV' hep hlk hfl hty0)
  have htag1 : st1.mem.read32 (exprAddr e + 0) = 1 := by simpa only [UInt32.add_zero] using ((read32_eq_of_memAgreeOn hag1 (c := exprAddr e) (by omega) (by omega) (by omega)).symm.trans htag)
  have hf1 : st1.mem.read32 (exprAddr e + 4) = fid := (read32_eq_of_memAgreeOn hag1 (c := exprAddr e + 4) (by rw [UInt32.toNat_add, h4n, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, h4n, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, h4n, Nat.mod_eq_of_lt (by omega)]; omega)).symm.trans hfidEq
  apply wp_localGet; wasm_norm; refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' hA1 heV 0 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro st2 ⟨hstk2, hg2, hm2⟩; rw [htag1] at hstk2; refine ⟨[1], by simp [hstk2, takeResults], ?_⟩; rw [hg2, hm2]
  apply wp_localSet; apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32LeU; apply wp_ifElse_true (by decide); unfold inferTypeFvarBranch
  apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call h207 decode_chk_expr_a (by rfl) (chk_expr_field_triple' hA1 heV 4 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro st3 ⟨hstk3, hg3, hm3⟩; rw [hf1] at hstk3; refine ⟨[fid], by simp [hstk3, takeResults], ?_⟩; rw [hg3, hm3]
  apply wp_localSet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Eqz; apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet; apply wp_i32Eqz; apply wp_localGet; apply wp_globalGet; apply wp_i32GtU; apply wp_i32Or; wasm_norm
  have hgtF : ¬(g 6 < fid) := by rw [UInt32.le_iff_toNat_le] at hfidLe; rw [UInt32.lt_iff_toNat_lt]; omega
  apply wp_ifElse_false (by simp [beq_false_of_ne hfidNe0, hgtF, boolToU32]); apply wp_nil; apply wp_localGet; wasm_norm
  have hLctxTr : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [fid], g, st1.mem, []⟩) [.i32Const 0x39000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0]
      (FuncPost (fun st' => st'.stack = [m.read32 (lctxAddr fid)] ∧ st'.globals = g ∧ st'.mem = st1.mem)) := by
    rintro _ rfl; unfold FuncPost; have hsp := A.lctx_sp_bound; rw [UInt32.le_iff_toNat_le] at hfidLe; unfold Kernel.lctxMaxEntries at hsp; have h4 : (4 : UInt32) &&& 31 = 4 := (by decide); have hms : Kernel.memSizeBytes = 2147483648 := rfl
    have hla : (lctxAddr fid).toNat = 0x39000000 + fid.toNat * 16 := by unfold lctxAddr; rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]; have h4m : (4 : UInt32).toNat % 32 = 4 := (by decide); have h39 : (0x39000000 : UInt32).toNat = 0x39000000 := (by decide); rw [h4m, h39, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
    apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; wasm_norm
    rw [show (0x39000000 : UInt32) + (fid <<< (4 &&& 31)) = lctxAddr fid by rw [h4]; rfl]
    apply wp_i32Load0 (by rw [hsz1]; have := A.mem_size; omega); apply wp_nil
    exact ⟨Or.inl rfl, by rw [(read32_eq_of_memAgreeOn hag1 (c := lctxAddr fid) (by omega) (by omega) (by omega)).symm], rfl, rfl⟩
  refine wp_call h18 decode_lctx_get_type (by rfl) (hLctxTr _ rfl) ?_
  rintro st4 ⟨hstk4, hg4, hm4⟩; refine ⟨[m.read32 (lctxAddr fid)], by simp [hstk4, takeResults], ?_⟩; rw [hg4, hm4]
  apply wp_ret; exact ⟨Or.inr trivial, rfl, rfl, hsz1, hag1, htyV, by rw [htyD]; exact Spec.HasType.fvar hfind⟩

-- 3. Cache-Miss `Sort` (`tag = 2`) Discharge on `allKernelEnv`

private def lvlInternOk (f : Nat) : Bool := f == FuncId.hash_mix || f == FuncId.set_error || f == FuncId.rehash_level_ht || f == 24
set_option maxRecDepth 8192 in
private theorem lvlInternOk_sub : ∀ f s, lvlInternOk f = true → verticalEnv f = some s → allKernelEnv f = some s := by
  intro f s hok hv; unfold lvlInternOk at hok; simp only [Bool.or_eq_true, beq_iff_eq] at hok; rcases hok with ((rfl | rfl) | rfl) | rfl <;> cases hv <;> rfl
set_option maxRecDepth 8192 in
private theorem lvlInternOk_closed : ∀ f s, lvlInternOk f = true → verticalEnv f = some s → ∀ b, Decode.decodeBody s.rawBytes = some b → instrsCallsOnly lvlInternOk b.instrs = true := by
  intro f s hok hv b hdec; unfold lvlInternOk at hok; simp only [Bool.or_eq_true, beq_iff_eq] at hok; rcases hok with ((rfl | rfl) | rfl) | rfl
  · cases hv; rw [decode_hash_mix] at hdec; cases hdec; rfl
  · cases hv; rw [Proofs.VerticalLeaf.decode_set_error] at hdec; cases hdec; rfl
  · cases hv; obtain ⟨b0, hb0, hok0⟩ : ∃ b0, Decode.decodeBody rawBody_rehash_level_ht = some b0 ∧ instrsCallsOnly lvlInternOk b0.instrs = true := ⟨_, rfl, rfl⟩
    rw [hb0] at hdec; cases hdec; exact hok0
  · cases hv

theorem level_mk_succ_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g (lRem + 1) eRem dRem) {lvl : UInt32} (hlV : S.f3.arena.lvlValid lvl) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [lvl], g, m, []⟩) [.i32Const 1, .localGet 0, .i32Const 0, .call FuncId.level_intern]
      (FuncPost (fun st' => ∃ lid : UInt32, st'.stack = [lid] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧ S1.f3.arena.lvlValid lid ∧ S1.f3.arena.denoteLevel lid = .succ (S.f3.arena.denoteLevel lvl))) := by
  have h29 : allKernelEnv FuncId.level_intern = some { numParams := 3, numResults := 1, rawBytes := rawBody_level_intern } := subVertical_allKernelEnv.get (by decide) rfl
  obtain ⟨hidLt, hnoRehash⟩ := B.levelStepBounds
  have hspecL : ValidNewLevel S.f3.arena 1 lvl 0 (.succ (S.f3.arena.denoteLevel lvl)) := Or.inl ⟨rfl, hlV, rfl⟩
  have hTrV := level_intern_complete_triple S.f3.arena hspecL hidLt hnoRehash B.lvlMaskLe S.hg18Pow2 (by have := S.hlvlOcc; have := B.lvlNoRehash; omega)
  rintro _ rfl; unfold FuncPost; apply wp_i32Const; apply wp_localGet; apply wp_i32Const; wasm_norm
  refine wp_call h29 decode_level_intern_full (by rfl)
    (Qcallee := fun st' => ∃ lid : UInt32, st'.stack = [lid] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
      ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧ S1.f3.arena.lvlValid lid ∧ S1.f3.arena.denoteLevel lid = .succ (S.f3.arena.denoteLevel lvl))
    ?_ (fun st1 ⟨lid, hstk1, B1, S1, hMono1, hlidV, hlidD⟩ =>
      ⟨[lid], by simp [hstk1, takeResults], wp_nil ⟨Or.inl rfl, lid, rfl, B1, S1, hMono1, hlidV, hlidD⟩⟩)
  obtain ⟨F, hF⟩ := hTrV _ rfl; refine ⟨F, fun fuel hf => ?_⟩; obtain ⟨c, st', hev, hc, hPost⟩ := hF fuel hf
  refine ⟨c, st', byteEvalInstrs_subEnvOn lvlInternOk_sub lvlInternOk_closed fuel _ _ c st' rfl hev, hc, ?_⟩
  rcases hPost with ⟨cur, hstk, hgs, hms, slot, hslotLe, hcurEq, hcurNe0, ht, ha, _⟩ | ⟨hstk, hgs, hmiss, hsz, h60, hocc', hagree⟩
  · have hcurV : S.f3.arena.lvlValid cur := by simpa [hcurEq] using S.f3.arena.lvl_ht_sound slot hslotLe (by rw [hcurEq]; exact hcurNe0)
    have hns := S.f3.arena.lvl_node_spec cur hcurV
    have hden : S.f3.arena.denoteLevel cur = .succ (S.f3.arena.denoteLevel lvl) := by
      cases hd : S.f3.arena.denoteLevel cur <;> rw [hd] at hns
      · exact absurd hns hcurNe0
      · obtain ⟨_, _, _, hda⟩ := hns; rw [ha] at hda; rw [hda]
      all_goals exact absurd hns.2.1 (by rw [ht]; decide)
    rw [hgs, hms]; exact ⟨cur, hstk, B.mono (by omega) (Nat.le_refl _) (Nat.le_refl _), S, ArenaMono.refl S.f3.arena, hcurV, hden⟩
  · have hExec : byteExecRaw verticalEnv fuel rawBody_level_intern [1, lvl, 0] g m = some ([g 2], setAt g 2 (g 2 + 1), st'.mem) := by
      unfold byteExecRaw; rw [decode_level_intern_full]; dsimp only; rw [hev]; rcases hc with rfl | rfl <;> simp [hstk, hgs]
    have he3 := exprAddr_toNat (g 3) S.hidLt; have hmax : exprMaxEntries = 20971519 := rfl
    have hcl : ∀ e, S.f3.arena.exprValid e → ∀ n ls, S.f3.arena.denoteExpr e = .const n ls → let bOff := m.read32 (exprAddr e + 8); let cLen := m.read32 (exprAddr e + 12)
        cLen.toNat = 0 ∨ (0x06800000 ≤ bOff.toNat ∧ bOff.toNat + cLen.toNat * 4 ≤ 0x36000000 ∧ ∀ l ∈ readU32ListFrom m bOff 0 cLen.toNat, l ≠ g 2) := fun e he n ls hde => by
      rcases S.hConstLo e he n ls hde with h0 | ⟨hlo, hhi, hlt⟩; · exact Or.inl (by rw [h0]; rfl)
      · exact Or.inr ⟨hlo, by have := S.hidLt; omega, fun l hl hEq => by have := hlt l hl; rw [hEq] at this; omega⟩
    have hdl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → let did := m.read32 (envHtAddr slot); did ≠ 0 → let daddr := declAddr did; let off := m.read32 (daddr + 8); let len := (m.read32 (daddr + 12)).toNat
        len = 0 ∨ (0x06800000 ≤ off.toNat ∧ off.toNat + len * 4 ≤ 0x36000000) := fun slot hs hne => by
      rcases S.hDeclLo slot hs hne with h0 | ⟨hlo, hhi⟩; · exact Or.inl h0
      · exact Or.inr ⟨hlo, by have := S.hidLt; omega⟩
    obtain ⟨_, _, A', hNewV, hNewD, hOldL, hEV, hED⟩ := level_intern_miss_sound S.f3.arena hspecL hmiss hidLt hnoRehash hcl hdl (S.hSortL1Fresh (g 2) (Nat.le_refl _)) hExec
    have hmid : memAgreeOn m st'.mem 0x06800000 0x37400000 := fun x h1 h2 => (hagree x (Or.inr (Or.inl ⟨h1, h2⟩))).symm
    have hg2p1 : (g 2 + 1).toNat = (g 2).toNat + 1 := by rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; unfold Kernel.levelMaxEntries at hidLt; omega
    have hrE : ∀ e off : UInt32, S.f3.arena.exprValid e → off.toNat ≤ 28 → st'.mem.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := fun e off he hoff => by
      have hlt := S.f3.arena.expr_valid_lt e he; have hea := exprAddr_toNat e hlt; exact (read32_eq_of_memAgreeOn hmid (c := exprAddr e + off) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
    have hrEnv : ∀ sl : UInt32, sl.toNat ≤ (g 40).toNat → st'.mem.read32 (envHtAddr sl) = m.read32 (envHtAddr sl) := fun sl hsl => by
      have hml := B.envMaskLe; have ha := envHtAddr_toNat sl (by omega); exact (read32_eq_of_memAgreeOn hmid (c := envHtAddr sl) (by omega) (by omega) (by omega)).symm
    have hrD : ∀ did off : UInt32, did.toNat < declMaxEntries → off.toNat ≤ 16 → st'.mem.read32 (declAddr did + off) = m.read32 (declAddr did + off) := fun did off hd hoff => by
      have hda := declAddr_toNat did hd; have hdm : declMaxEntries = 524287 := rfl; exact (read32_eq_of_memAgreeOn hmid (c := declAddr did + off) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
    let hF3' : F3KernelState st'.mem (setAt g 2 (g 2 + 1)) env :=
      { arena := A', validEnv := S.f3.validEnv, hgInit := S.f3.hgInit, hclean60 := by rw [h60]; exact S.f3.hclean60,
        hdidLtCnt := fun sl hsl => by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hsl ⊢; rw [hrEnv sl hsl]; exact S.f3.hdidLtCnt sl hsl,
        hAuxDisjExpr := fun e he n ls hde => by rw [hEV] at he; rw [hED] at hde; rw [hrE e 8 he (by decide), hrE e 12 he (by decide)]; exact S.f3.hAuxDisjExpr e he n ls hde,
        hAuxDisjDecl := fun sl hsl => by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hsl ⊢; rw [hrEnv sl hsl]; intro hne; have hlt := (S.f3.arena.env_ht_sound sl hsl hne).1; rw [hrD _ 8 hlt (by decide), hrD _ 12 hlt (by decide)]; exact S.f3.hAuxDisjDecl sl hsl hne }
    let hS' : CompleteState st'.mem (setAt g 2 (g 2 + 1)) env :=
      { f3 := hF3', hidNe0 := S.hidNe0, hidLt := S.hidLt, hfresh := fun e he => by change A'.exprValid e at he; rw [hEV] at he; exact S.hfresh e he, hg18Pow2 := S.hg18Pow2, hg40Pow2 := S.hg40Pow2,
        hfmaxAll := fun e he => by change A'.exprValid e at he; rw [hEV] at he; unfold FmaxBitInv; rw [hrE e 28 he (by decide)]; exact S.hfmaxAll e he,
        hlvlOcc := by simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hg2p1]; have := S.hlvlOcc; omega,
        henvOcc := by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [show envHtOccupied st'.mem (g 40) = envHtOccupied m (g 40) by unfold envHtOccupied; apply List.countP_congr; intro i hi; rw [List.mem_range] at hi; have hml := B.envMaskLe; have hiu : (UInt32.ofNat i).toNat = i := (by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)); simp [hrEnv (UInt32.ofNat i) (by omega)]]; exact S.henvOcc,
        hSortL1Fresh := fun id hid1 hid2 => by simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hg2p1] at hid1 ⊢; have ha := sortL1Addr_toNat id hid2; rw [(read32_eq_of_memAgreeOn hmid (c := sortL1Addr id) (by omega) (by omega) (by omega)).symm]; exact S.hSortL1Fresh id (by omega) hid2,
        hInferFresh := fun id hid s hs => by
          simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hid ⊢
          have hca : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]; have h4 : (4 : UInt32).toNat % 32 = 4 := (by decide); have h36 : (0x36000000 : UInt32).toNat = 0x36000000 := (by decide); rw [h4, h36, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
          have h12 : ((0x36000000 : UInt32) + (s <<< 4) + 12).toNat = 0x36000000 + s.toNat * 16 + 12 := by rw [UInt32.toNat_add, hca]; have : (12 : UInt32).toNat = 12 := rfl; omega
          have hep : cacheEpochValid (setAt g 2 (g 2 + 1)) (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) = cacheEpochValid g (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) := by unfold cacheEpochValid; simp [setAt]
          rw [(read32_eq_of_memAgreeOn hmid (c := (0x36000000 : UInt32) + (s <<< 4)) (by omega) (by omega) (by omega)).symm, (read32_eq_of_memAgreeOn hmid (c := (0x36000000 : UInt32) + (s <<< 4) + 12) (by omega) (by omega) (by omega)).symm, hep]; exact S.hInferFresh id hid s hs,
        hConstLo := fun e he n ls hde => by
          change A'.exprValid e at he; change A'.denoteExpr e = .const n ls at hde; rw [hEV] at he; rw [hED] at hde; dsimp only; rw [hrE e 8 he (by decide), hrE e 12 he (by decide)]; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hg2p1]
          rcases S.hConstLo e he n ls hde with h0 | ⟨hlo, hhi, hltL⟩; · exact Or.inl h0
          · refine Or.inr ⟨hlo, hhi, fun l hl => ?_⟩; have hidLtN : (g 3).toNat < 20971519 := S.hidLt; rw [← readU32ListFrom_eq_of_memAgreeOn hmid 0 _ (by omega) (by omega) (by omega)] at hl; have := hltL l hl; omega,
        hDeclLo := fun sl hsl => by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hsl ⊢; rw [hrEnv sl hsl]; intro hne; have hlt := (S.f3.arena.env_ht_sound sl hsl hne).1; rw [hrD _ 8 hlt (by decide), hrD _ 12 hlt (by decide)]; exact S.hDeclLo sl hsl hne }
    rw [hgs]; exact ⟨g 2, hstk, B.consumeLevel hsz h60, hS', ⟨fun e he => ⟨by rw [hEV]; exact he, by rw [hED]⟩, hOldL⟩, hNewV, hNewD⟩

theorem inferTypeComplete_sort_miss_mono_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g (lRem + 1) eRem dRem)
    {e : UInt32} {u : VLevel} (heV : S.f3.arena.exprValid e) (heD : S.f3.arena.denoteExpr e = .sort u)
    (hMiss : m.read32 (inferCacheSlotAddr e) ≠ e ∨ m.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨ cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = false)
    (hL1Hit : ∀ {m' g'} (S' : CompleteState m' g' env) (lid : UInt32), ArenaMono S.f3.arena S'.f3.arena → S'.f3.arena.lvlValid lid → S'.f3.arena.denoteLevel lid = .succ u →
      lid.toNat < 256 ∧ (m'.read32 (sortL1Addr lid) == 1 || m'.read32 (sortL1Addr lid) == (g' 14 <<< 1)) = true) :
    ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => ∃ ty : UInt32, ty ≠ 0 ∧ st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid ty ∧ Spec.HasType env [] (.sort u) (S2.f3.arena.denoteExpr ty))) := by
  have hspec := S.f3.arena.expr_node_spec e heV; rw [heD] at hspec; obtain ⟨htag, hlvlV, hlvlD⟩ := hspec
  have h30 : allKernelEnv FuncId.level_mk_succ = some { numParams := 1, numResults := 1, rawBytes := rawBody_level_mk_succ } := subVertical_allKernelEnv.get (by decide) rfl
  have h63 : allKernelEnv FuncId.expr_mk_unary_cached = some { numParams := 6, numResults := 1, rawBytes := rawBody_expr_mk_unary_cached } := subVertical_allKernelEnv.get (by decide) rfl
  have h66 : allKernelEnv FuncId.expr_mk_sort = some { numParams := 1, numResults := 1, rawBytes := rawBody_expr_mk_sort } := subVertical_allKernelEnv.get (by decide) rfl
  have htr := infer_type_miss_dispatch_mono subVertical_allKernelEnv S B heV (by rw [htag]; decide) hMiss (l2 := lRem) (e2 := eRem) ?_
  · obtain ⟨body, hdec, hT⟩ := htr; exact ⟨body, hdec, fun st hst => wp_conseq (hT st hst) (by rintro c st' ⟨hc, ty, hty0, hstk, B2, S2, hM, hV, hTp⟩; rw [heD] at hTp; exact ⟨hc, ty, hty0, hstk, B2, S2, hM, hV, hTp⟩)⟩
  · intro m1 B1 S1 litNatB litStrB projB hMono1 _ _
    unfold inferTypeDispatch inferTypeSortBranch; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; wasm_norm
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, htag]; apply wp_ifElse_true (by decide); apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hlvlV1, hlvlD1⟩ := hMono1.2 _ hlvlV
    refine wp_call h30 decode_level_mk_succ (by rfl) (level_mk_succ_complete_allKernelEnv S1 B1 hlvlV1 _ rfl) ?_
    rintro stL ⟨lid, hstkL, BL, SL, hMonoL, hlidV, hlidD⟩; refine ⟨[lid], by simp [hstkL, takeResults], ?_⟩
    have hlidDu : SL.f3.arena.denoteLevel lid = .succ u := by rw [hlidD, hlvlD1, hlvlD]
    obtain ⟨hlidLt256, hL1Live⟩ := hL1Hit SL lid (hMono1.trans hMonoL) hlidV hlidDu; obtain ⟨rV, rD⟩ := SL.f3.arena.sort_l1_sound lid hlidLt256 hlidV hL1Live
    have h66Tr : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [lid], stL.globals, stL.mem, []⟩) exprMkSortInstrs
        (FuncPost (fun st' => st'.stack = [stL.mem.read32 (sortL1Addr lid + 4)] ∧ st'.globals = stL.globals ∧ st'.mem = stL.mem)) := by
      rintro _ rfl; unfold exprMkSortInstrs FuncPost; have hms : Kernel.memSizeBytes = 2147483648 := rfl; have hszL := SL.f3.arena.mem_size; have h37 : (0x37400000 : UInt32).toNat = 0x37400000 := rfl
      apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_localGet; wasm_norm; apply wp_i32Load8U_add (by omega) (by omega); apply wp_i32Const; apply wp_i32Shl; apply wp_i32Const; apply wp_i32Const
      obtain ⟨missB, tailB, hdec63⟩ := decode_expr_mk_unary_cached_l1_struct
      let fl := (stL.mem.read8 (lid + 0x37400000)).toUInt32 <<< ((1 : UInt32) &&& 31)
      have hTr63 : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [2, lid, 0, fl, 0x35201800, 256], stL.globals, stL.mem, []⟩)
          ([.localGet 1, .localGet 5, .i32LtU, .ifElse .empty ([.localGet 4, .localGet 1, .i32Const 3, .i32Shl, .i32Add, .localSet 7,
            .globalGet 14, .i32Const 1, .i32Shl, .localSet 8, .localGet 7, .i32Load 2 0, .localSet 9,
            .localGet 9, .i32Const 1, .i32Eq, .localGet 9, .localGet 8, .i32Eq, .i32Or, .ifElse .empty [.localGet 7, .i32Load 2 4, .ret] []] ++ missB) []] ++ tailB)
          (FuncPost (fun st' => st'.stack = [stL.mem.read32 (sortL1Addr lid + 4)] ∧ st'.globals = stL.globals ∧ st'.mem = stL.mem)) := by
        rintro _ rfl; unfold FuncPost; simp only [List.cons_append, List.nil_append]; apply wp_localGet; apply wp_localGet; apply wp_i32LtU; wasm_norm
        have hlt256 : lid < 256 := by rw [UInt32.lt_iff_toNat_lt]; exact hlidLt256
        apply wp_ifElse_true (by simp [hlt256, boolToU32])
        apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet; apply wp_globalGet; apply wp_i32Const; apply wp_i32Shl; apply wp_localSet; wasm_norm
        have h3s : (3 : UInt32) &&& 31 = 3 := (by decide); have h1s : (1 : UInt32) &&& 31 = 1 := (by decide); have hca := sortL1Addr_toNat lid hlidLt256; have h4n : (4 : UInt32).toNat = 4 := rfl
        apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        rw [show (0x35201800 : UInt32) + lid <<< (3 &&& 31) = sortL1Addr lid by rw [h3s]; rfl]; apply wp_i32Load0 (by omega); apply wp_localSet
        apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_i32Or; wasm_norm
        simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h1s]
        apply wp_ifElse_true (by simp [hL1Live, boolToU32]); apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        apply wp_i32Load_add (by omega) (by omega); apply wp_ret; exact ⟨Or.inr trivial, rfl, rfl, rfl⟩
      refine wp_call h63 hdec63 (by rfl) (hTr63 _ rfl) ?_
      rintro stS ⟨hstkS, hgS, hmS⟩; rw [hgS, hmS]; exact ⟨[stL.mem.read32 (sortL1Addr lid + 4)], by simp [hstkS, takeResults], wp_nil ⟨Or.inl rfl, rfl, rfl, rfl⟩⟩
    refine wp_call h66 decode_expr_mk_sort (by rfl) (h66Tr _ rfl) ?_
    rintro stS ⟨hstkS, hgS, hmS⟩; refine ⟨[stL.mem.read32 (sortL1Addr lid + 4)], by simp [hstkS, takeResults], ?_⟩; rw [hgS, hmS]; apply wp_localSet; apply wp_br
    refine Or.inr ⟨rfl, by simp [setAt, initLocals], by simp [setAt], rfl, SL.f3.arena.expr_valid_ne0 _ rV, BL, SL, hMonoL, rV, ?_⟩
    simp only [setAt, beq_self_eq_true, ↓reduceIte]; rw [heD, rD, hlidDu]; exact Spec.HasType.sort u

-- 4. Cache-Miss `Const` (`tag = 3`), `MData` (`tag = 11`), `App`/`Lam`/`ForallE`

theorem env_find_hit_triple {envM : ModuleEnv} (hsub : SubVerticalNonTyping envM)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {name target did : UInt32} (hnameLt : name.toNat < 2097151) (hg5 : 1 < (g 5).toNat)
    (hg40Pow : IsPow2Mask (g 40)) (hmaskLe : (g 40).toNat ≤ 0xFFFFF) (htargetLe : target.toNat ≤ (g 40).toNat)
    (hdidEq : m.read32 (envHtAddr target) = did) (hdidNe0 : did ≠ 0) (hdidName : m.read32 (declAddr did + 4) = name)
    (hPath : ∀ s : UInt32, s.toNat ≤ (g 40).toNat → distMod (g 40) s target ≤ distMod (g 40) (chkNameHash m name &&& g 40) target →
      s ≠ target → m.read32 (envHtAddr s) ≠ 0 ∧ m.read32 (declAddr (m.read32 (envHtAddr s)) + 4) ≠ name) :
    WasmTriple envM (fun st => st = ⟨initLocals [name], g, m, []⟩) envFindInstrs (FuncPost (fun st' => st'.stack = [did] ∧ st'.globals = g ∧ st'.mem = m)) := by
  have henvHash : envM FuncId.chk_name_hash = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_name_hash } := hsub.get (by decide) rfl
  have henvAddr : envM FuncId.chk_decl_addr = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := hsub.get (by decide) rfl
  have hms : Kernel.memSizeBytes = 2147483648 := rfl; have hmem := A.mem_size
  rintro _ rfl; unfold envFindInstrs FuncPost; apply wp_globalGet; apply wp_i32Const; apply wp_i32LeU
  have hg5n : ¬(g 5 ≤ 1) := by rw [UInt32.le_iff_toNat_le]; have : (1 : UInt32).toNat = 1 := rfl; omega
  apply wp_ifElse_false (by simp [hg5n, boolToU32]); apply wp_nil
  apply wp_globalGet; apply wp_localSet; apply wp_localGet; wasm_norm
  refine wp_call henvHash decode_chk_name_hash (by rfl) (chk_name_hash_triple name hnameLt A.mem_size _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩; refine ⟨[chkNameHash m name], by simp [hstk1, takeResults], ?_⟩; rw [hg1, hm1]
  apply wp_localGet; apply wp_i32And; apply wp_localSet; apply wp_i32Const; apply wp_localSet; apply wp_block
  let s0 := chkNameHash m name &&& g 40
  let Inv : StatePred := fun s => s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧ s.locals 0 = name ∧ s.locals 1 = g 40 ∧
    (s.locals 2).toNat ≤ (g 40).toNat ∧ (s.locals 3).toNat + distMod (g 40) (s.locals 2) target = distMod (g 40) s0 target
  refine wp_loop Inv (fun s => distMod (g 40) (s.locals 2) target) ?_ ?_
  · refine ⟨rfl, rfl, rfl, by simp [setAt, initLocals], by simp [setAt], ?_, by simp [setAt, s0]⟩
    simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [UInt32.toNat_and]; exact Nat.and_le_right
  · intro k s ⟨⟨hgs, hms', hstks, hl0, hl1, hl2, hdist⟩, hmeas⟩
    rcases s with ⟨loc, gs, ms, stks⟩; dsimp only at hgs hms' hstks hl0 hl1 hl2 hdist hmeas; cases hgs; cases hms'; cases hstks
    unfold envFindLoopBody; apply wp_localGet; apply wp_localGet; apply wp_i32GtU; rw [hl1]
    have hdistLe : distMod (g 40) s0 target ≤ (g 40).toNat := by unfold distMod; split <;> omega
    have hgtF : (boolToU32 (g 40 < loc 3) != 0) = false := by
      have : ¬(g 40 < loc 3) := by rw [UInt32.lt_iff_toNat_lt]; omega
      simp [this, boolToU32]
    refine wp_brIf (fun h => by rw [hgtF] at h; cases h) (fun _ => ?_)
    have ha := envHtAddr_toNat (loc 2) (by omega); have h2s : (2 : UInt32) &&& 31 = 2 := (by decide)
    apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
    rw [show (0x34800000 : UInt32) + loc 2 <<< (2 &&& 31) = envHtAddr (loc 2) by rw [h2s]; rfl]
    apply wp_i32Load0 (by omega); apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; wasm_norm
    by_cases hHit : loc 2 = target
    · rw [hHit, hdidEq]; apply wp_ifElse_false (by rw [beq_false_of_ne hdidNe0]; rfl); apply wp_nil
      have hdlt := (A.env_ht_sound target htargetLe (by rw [hdidEq]; exact hdidNe0)).1; rw [hdidEq] at hdlt
      have hda := declAddr_toNat did hdlt; have hdm : declMaxEntries = 524287 := rfl; have h4n : (4 : UInt32).toNat = 4 := rfl
      apply wp_localGet; wasm_norm; refine wp_call henvAddr Proofs.DeclAlloc.decode_chk_decl_addr (by rfl) (chk_decl_addr_triple envM did g m _ rfl) ?_
      rintro stA ⟨hstkA, hgA, hmA⟩; refine ⟨[declAddr did], by simp [hstkA, takeResults], ?_⟩; rw [hgA, hmA]
      apply wp_i32Const; apply wp_i32Add; apply wp_i32Load0 (by rw [UInt32.toNat_add, hda, h4n, Nat.mod_eq_of_lt (by omega)]; omega)
      rw [hdidName]; apply wp_localSet; apply wp_localGet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0]
      apply wp_i32Eq; apply wp_ifElse_true (by simp [boolToU32]); apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ret; exact ⟨Or.inr trivial, rfl, rfl, rfl⟩
    · obtain ⟨hcurNe0, hcurNameNe⟩ := hPath (loc 2) hl2 (by dsimp only [s0] at hdist; omega) hHit
      apply wp_ifElse_false (by rw [beq_false_of_ne hcurNe0]; rfl); apply wp_nil
      have hdlt := (A.env_ht_sound (loc 2) hl2 hcurNe0).1; have hda := declAddr_toNat _ hdlt; have hdm : declMaxEntries = 524287 := rfl; have h4n : (4 : UInt32).toNat = 4 := rfl
      apply wp_localGet; wasm_norm; refine wp_call henvAddr Proofs.DeclAlloc.decode_chk_decl_addr (by rfl) (chk_decl_addr_triple envM _ g m _ rfl) ?_
      rintro stA ⟨hstkA, hgA, hmA⟩; refine ⟨[declAddr (m.read32 (envHtAddr (loc 2)))], by simp [hstkA, takeResults], ?_⟩; rw [hgA, hmA]
      apply wp_i32Const; apply wp_i32Add; apply wp_i32Load0 (by rw [UInt32.toNat_add, hda, h4n, Nat.mod_eq_of_lt (by omega)]; omega)
      apply wp_localSet; apply wp_localGet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0]
      apply wp_i32Eq; apply wp_ifElse_false (by rw [beq_false_of_ne hcurNameNe]; rfl); apply wp_nil
      apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl1]
      apply wp_i32And; apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet; apply wp_br; wasm_norm
      obtain ⟨hs1Le, hdistLt⟩ := distMod_step_lt hg40Pow (by omega) hl2 htargetLe hHit
      refine ⟨⟨rfl, rfl, rfl, by simp [setAt, hl0], by simp [setAt, hl1], by simp [setAt]; exact hs1Le, ?_⟩, by simp; omega⟩
      have hl3p1 : (loc 3 + 1).toNat = (loc 3).toNat + 1 := by rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
      have hstep1 : distMod (g 40) ((loc 2 + 1) &&& g 40) target + 1 = distMod (g 40) (loc 2) target := by
        rw [hg40Pow (loc 2) hl2]; unfold distMod
        by_cases htop : loc 2 = g 40
        · simp only [htop, ↓reduceIte, show (0 : UInt32).toNat = 0 from rfl, Nat.zero_le]
          have hlt : target.toNat < (g 40).toNat := by have hne : target.toNat ≠ (g 40).toNat := fun h => hHit (htop.trans (u32_eq_of_toNat h.symm)); omega
          simp only [show ¬((g 40).toNat ≤ target.toNat) by omega, ↓reduceIte]; omega
        · simp only [htop, ↓reduceIte]; have hltM : (loc 2).toNat < (g 40).toNat := by have hne : (loc 2).toNat ≠ (g 40).toNat := fun h => htop (u32_eq_of_toNat h); omega
          have h1 : (loc 2 + 1).toNat = (loc 2).toNat + 1 := by rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
          rw [h1]; have hneN : (loc 2).toNat ≠ target.toNat := fun h => hHit (u32_eq_of_toNat h)
          by_cases hle : (loc 2).toNat ≤ target.toNat
          · simp only [show (loc 2).toNat + 1 ≤ target.toNat by omega, hle, ↓reduceIte]; omega
          · simp only [show ¬((loc 2).toNat + 1 ≤ target.toNat) by omega, hle, ↓reduceIte]; omega
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl3p1]; omega

theorem r2_subst_levels_no_lp_triple {envM : ModuleEnv} (hsub : SubVerticalNonTyping envM)
    {m : ByteMem} {g : Nat → UInt32} {e pOff aOff n : UInt32} (hsize : Kernel.memSizeBytes ≤ m.sizeBytes) (heLt : e.toNat < exprMaxEntries) (hnoLp : exprHasLpBit m e = false) :
    WasmTriple envM (fun st => st = ⟨initLocals [e, pOff, aOff, n], g, m, []⟩) r2SubstLevelsInstrs (FuncPost (fun st' => st'.stack = [e] ∧ st'.globals = g ∧ st'.mem = m)) := by
  have h49 : envM FuncId.expr_get_has_lp = some { numParams := 1, numResults := 1, rawBytes := rawBody_expr_get_has_lp } := hsub.get (by decide) rfl
  have h85 : envM FuncId.expr_subst_levels = some { numParams := 4, numResults := 1, rawBytes := rawBody_expr_subst_levels } := hsub.get (by decide) rfl
  obtain ⟨rest85, hdec85⟩ := decode_expr_subst_levels_prefix
  have htr49 : WasmTriple envM (fun st => st = ⟨initLocals [e], g, m, []⟩) [.localGet 0, .i32Const 3, .i32ShrU, .i32Load8U 0 0x62000000, .localGet 0, .i32Const 7, .i32And, .i32ShrU, .i32Const 1, .i32And]
      (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m)) := by
    rintro _ rfl; unfold FuncPost; have hms : Kernel.memSizeBytes = 2147483648 := rfl; have hmax : exprMaxEntries = 20971519 := rfl
    have hbit0 : ((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7) &&& 1) = 0 := by unfold exprHasLpBit at hnoLp; simpa [bne_eq_false_iff_eq] using hnoLp
    have h3 : (3 : UInt32) &&& 31 = 3 := (by decide); have hbase : (0x62000000 : UInt32).toNat = 1644167168 := rfl
    have hsh : (e >>> (3 &&& 31)).toNat = e.toNat / 8 := by rw [h3, UInt32.toNat_shiftRight]; have h3m : (3 : UInt32).toNat % 32 = 3 := (by decide); rw [h3m, Nat.shiftRight_eq_div_pow]
    apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU; wasm_norm; apply wp_i32Load8U_add (by omega) (by omega)
    apply wp_localGet; apply wp_i32Const; apply wp_i32And; apply wp_i32ShrU; apply wp_i32Const; apply wp_i32And; apply wp_nil; wasm_norm
    have h31 : (e &&& 7) &&& 31 = e &&& 7 := by apply u32_eq_of_toNat; have hle : (e &&& 7).toNat ≤ 7 := by rw [UInt32.toNat_and]; exact Nat.and_le_right
                                                rw [UInt32.toNat_and]; have : (31 : UInt32).toNat = 2 ^ 5 - 1 := rfl; rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    exact ⟨Or.inl trivial, by rw [h3, UInt32.add_comm (e >>> 3) 0x62000000, h31, hbit0], trivial, trivial⟩
  have htr85 : WasmTriple envM (fun st => st = ⟨initLocals [e, pOff, aOff, n], g, m, []⟩)
      ([.localGet 3, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [], .i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 4,
        .localGet 0, .call FuncId.expr_get_has_lp, .i32Eqz, .ifElse .empty [.localGet 0, .ret] []] ++ rest85)
      (FuncPost (fun st' => st'.stack = [e] ∧ st'.globals = g ∧ st'.mem = m)) := by
    rintro _ rfl; unfold FuncPost; simp only [List.cons_append, List.nil_append]; apply wp_localGet; apply wp_i32Eqz; wasm_norm
    by_cases hn0 : n = 0
    · subst hn0; apply wp_ifElse_true (by decide); apply wp_localGet; apply wp_ret; exact ⟨Or.inr rfl, rfl, rfl, rfl⟩
    · apply wp_ifElse_false (by rw [beq_false_of_ne hn0]; rfl); apply wp_nil; apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
      apply wp_localGet; wasm_norm; refine wp_call h49 decode_expr_get_has_lp (by rfl) (htr49 _ rfl) ?_
      rintro st1 ⟨hstk1, hg1, hm1⟩; refine ⟨[0], by simp [hstk1, takeResults], ?_⟩; rw [hg1, hm1]
      apply wp_i32Eqz; apply wp_ifElse_true (by decide); apply wp_localGet; apply wp_ret; exact ⟨Or.inr rfl, rfl, rfl, rfl⟩
  rintro _ rfl; unfold r2SubstLevelsInstrs FuncPost; apply wp_globalGet; apply wp_localSet; apply wp_globalGet; apply wp_localSet
  apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; wasm_norm
  refine wp_call h85 hdec85 (by rfl) (htr85 _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩; refine ⟨[e], by simp [hstk1, takeResults], ?_⟩; rw [hg1, hm1]
  apply wp_localSet; apply wp_globalGet; apply wp_localGet; apply wp_i32Eq; wasm_norm
  apply wp_ifElse_true (by simp [boolToU32]); apply wp_localGet; apply wp_globalSet; apply wp_nil; apply wp_localGet; apply wp_nil
  exact ⟨Or.inl rfl, rfl, funext fun i => by by_cases hi : i = 4 <;> simp [setAt, hi], rfl⟩

theorem inferTypeComplete_const_miss_mono_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e : UInt32} {c : VName} {ls : List VLevel} {d : VDecl} {target did : UInt32}
    (heV : S.f3.arena.exprValid e) (heD : S.f3.arena.denoteExpr e = .const c ls) (hcLt : c.toNat < 2097151) (hg5 : 1 < (g 5).toNat)
    (htargetLe : target.toNat ≤ (g 40).toNat) (hdidEq : m.read32 (envHtAddr target) = did) (hdidNe0 : did ≠ 0) (hdidName : m.read32 (declAddr did + 4) = c)
    (hFind : VEnv.find? env c = some d) (hLen : ls.length = d.lparams.length) (hNoLp : ls ≠ [] → d.type.hasLevelParam = false)
    (hPath : ∀ s : UInt32, s.toNat ≤ (g 40).toNat → distMod (g 40) s target ≤ distMod (g 40) (chkNameHash m c &&& g 40) target →
      s ≠ target → m.read32 (envHtAddr s) ≠ 0 ∧ m.read32 (declAddr (m.read32 (envHtAddr s)) + 4) ≠ c)
    (hMiss : m.read32 (inferCacheSlotAddr e) ≠ e ∨ m.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨ cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = false) :
    ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => ∃ ty : UInt32, ty ≠ 0 ∧ st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid ty ∧ Spec.HasType env [] (.const c ls) (S2.f3.arena.denoteExpr ty))) := by
  have hspec := S.f3.arena.expr_node_spec e heV; rw [heD] at hspec; obtain ⟨htag, hcEq, hlsLen, _⟩ := hspec
  have h223 : allKernelEnv FuncId.env_find = some { numParams := 1, numResults := 1, rawBytes := rawBody_env_find } := subVertical_allKernelEnv.get (by decide) rfl
  have h213 : allKernelEnv FuncId.chk_decl_addr = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := subVertical_allKernelEnv.get (by decide) rfl
  have h148 : allKernelEnv FuncId.r2_subst_levels = some { numParams := 4, numResults := 1, rawBytes := rawBody_r2_subst_levels } := subVertical_allKernelEnv.get (by decide) rfl
  obtain ⟨hdlt, d', hfind', _, hlpLen', _, htyV', htyD'⟩ := S.f3.arena.env_ht_sound target htargetLe (by rw [hdidEq]; exact hdidNe0)
  rw [hdidEq, hdidName, hFind] at hfind'; cases hfind'; rw [hdidEq] at hdlt hlpLen' htyV' htyD'
  have htr := infer_type_miss_dispatch_mono subVertical_allKernelEnv S B heV (by rw [htag]; decide) hMiss (l2 := lRem) (e2 := eRem) ?_
  · obtain ⟨body, hdec, hT⟩ := htr; exact ⟨body, hdec, fun st hst => wp_conseq (hT st hst) (by rintro c st' ⟨hc, ty, hty0, hstk, B2, S2, hM, hV, hTp⟩; rw [heD] at hTp; exact ⟨hc, ty, hty0, hstk, B2, S2, hM, hV, hTp⟩)⟩
  · intro m1 B1 S1 litNatB litStrB projB hMono1 hsz1 hag1
    have hms : Kernel.memSizeBytes = 2147483648 := rfl; have hda := declAddr_toNat did hdlt; have hdm : declMaxEntries = 524287 := rfl
    have h4n : (4 : UInt32).toNat = 4 := rfl; have h8n : (8 : UInt32).toNat = 8 := rfl; have h12n : (12 : UInt32).toNat = 12 := rfl; have h16n : (16 : UInt32).toNat = 16 := rfl
    have hrDecl1 : ∀ off : UInt32, off.toNat ≤ 16 → m1.read32 (declAddr did + off) = m.read32 (declAddr did + off) := fun off hoff =>
      (read32_eq_of_memAgreeOn hag1 (c := declAddr did + off) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
    have hrEnv1 : ∀ sl : UInt32, sl.toNat ≤ (g 40).toNat → m1.read32 (envHtAddr sl) = m.read32 (envHtAddr sl) := fun sl hsl => by
      have hml := B.envMaskLe; have ha := envHtAddr_toNat sl (by omega); exact (read32_eq_of_memAgreeOn hag1 (c := envHtAddr sl) (by omega) (by omega) (by omega)).symm
    have hHash1 : chkNameHash m1 c = chkNameHash m c := by
      unfold chkNameHash; have hna : ((0x0200000C : UInt32) + (c <<< 4)).toNat = 0x0200000C + c.toNat * 16 := by
        rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]; have h4 : (4 : UInt32).toNat % 32 = 4 := (by decide); have h02 : (0x0200000C : UInt32).toNat = 0x0200000C := (by decide); rw [h4, h02, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
      rw [(read32_eq_of_memAgreeOn hag1 (c := (0x0200000C : UInt32) + (c <<< 4)) (by omega) (by omega) (by omega)).symm]
    have hPath1 : ∀ s : UInt32, s.toNat ≤ (g 40).toNat → distMod (g 40) s target ≤ distMod (g 40) (chkNameHash m1 c &&& g 40) target →
        s ≠ target → m1.read32 (envHtAddr s) ≠ 0 ∧ m1.read32 (declAddr (m1.read32 (envHtAddr s)) + 4) ≠ c := by
      intro s hs hd hne; rw [hHash1] at hd; obtain ⟨h1, h2⟩ := hPath s hs hd hne; rw [hrEnv1 s hs]; refine ⟨h1, ?_⟩
      have hdltS := (S.f3.arena.env_ht_sound s hs h1).1; have hdaS := declAddr_toNat _ hdltS
      rw [(read32_eq_of_memAgreeOn hag1 (c := declAddr _ + 4) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm]; exact h2
    unfold inferTypeDispatch inferTypeConstBranch
    apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, htag]; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_true (by decide); apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hcEq]
    refine wp_call h223 decode_env_find (by rfl) (env_find_hit_triple subVertical_allKernelEnv S1.f3.arena hcLt hg5 S1.hg40Pow2 B1.envMaskLe htargetLe (by rw [hrEnv1 target htargetLe, hdidEq]) hdidNe0 (by rw [hrDecl1 4 (by decide), hdidName]) hPath1 _ rfl) ?_
    rintro stF ⟨hstkF, hgF, hmF⟩; refine ⟨[did], by simp [hstkF, takeResults], ?_⟩; rw [hgF, hmF]
    apply wp_localSet; apply wp_localGet; wasm_norm; apply wp_i32Eqz; apply wp_ifElse_false (by rw [beq_false_of_ne hdidNe0]; rfl); apply wp_nil
    apply wp_localGet; wasm_norm; refine wp_call h213 Proofs.DeclAlloc.decode_chk_decl_addr (by rfl) (chk_decl_addr_triple allKernelEnv did g m1 _ rfl) ?_
    rintro stA ⟨hstkA, hgA, hmA⟩; refine ⟨[declAddr did], by simp [hstkA, takeResults], ?_⟩; rw [hgA, hmA]
    apply wp_localSet; apply wp_localGet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply wp_i32Load_add (by omega) (by rw [hsz1]; have := S.f3.arena.mem_size; omega); rw [hrDecl1 12 (by decide)]
    apply wp_i32Ne; apply wp_ifElse_false (by rw [show m.read32 (exprAddr e + 12) = m.read32 (declAddr did + 12) from u32_eq_of_toNat (by omega)]; simp [boolToU32]); apply wp_nil
    apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; obtain ⟨htyV1, htyD1⟩ := hMono1.1 _ htyV'
    have hTypC : Spec.HasType env [] (.const c ls) (S1.f3.arena.denoteExpr (m.read32 (declAddr did + 16))) := by
      have hT := Spec.HasType.const (lctx := []) hFind hLen; rw [htyD1, htyD']
      cases ls with
      | nil => have hlp0 : d.lparams = [] := List.eq_nil_of_length_eq_zero hLen.symm; rw [hlp0, VExpr.substLevels_nil] at hT; exact hT
      | cons l ls' => rw [VExpr.substLevels_of_no_lp d.lparams (l :: ls') d.type (hNoLp (by simp))] at hT; exact hT
    by_cases hc0 : m.read32 (exprAddr e + 12) = 0
    · apply wp_ifElse_false (by rw [hc0]; decide); apply wp_localGet; wasm_norm; apply wp_i32Load_add (by omega) (by rw [hsz1]; have := S.f3.arena.mem_size; omega)
      rw [hrDecl1 16 (by decide)]; apply wp_localSet; apply wp_nil; apply wp_br
      exact Or.inr ⟨rfl, by simp [setAt, initLocals], by simp [setAt], rfl, S1.f3.arena.expr_valid_ne0 _ htyV1, B1, S1, ArenaMono.refl S1.f3.arena, htyV1, by rw [heD]; exact hTypC⟩
    · apply wp_ifElse_true (by simp [bne_iff_ne, hc0]); apply wp_localGet; wasm_norm; apply wp_i32Load_add (by omega) (by rw [hsz1]; have := S.f3.arena.mem_size; omega); rw [hrDecl1 16 (by decide)]
      apply wp_localGet; wasm_norm; apply wp_i32Load_add (by omega) (by rw [hsz1]; have := S.f3.arena.mem_size; omega); apply wp_localGet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      have hnoLp1 : exprHasLpBit m1 (m.read32 (declAddr did + 16)) = false := by rw [S1.f3.arena.expr_lp_sound _ htyV1, htyD1, htyD']; exact hNoLp (fun h => hc0 (u32_eq_of_toNat (by rw [h] at hlsLen; exact hlsLen.symm)))
      refine wp_call h148 decode_r2_subst_levels (by rfl) (r2_subst_levels_no_lp_triple subVertical_allKernelEnv S1.f3.arena.mem_size (S1.f3.arena.expr_valid_lt _ htyV1) hnoLp1 _ rfl) ?_
      rintro stS ⟨hstkS, hgS, hmS⟩; refine ⟨[m.read32 (declAddr did + 16)], by simp [hstkS, takeResults], ?_⟩; rw [hgS, hmS]; apply wp_localSet; apply wp_nil; apply wp_br
      exact Or.inr ⟨rfl, by simp [setAt, initLocals], by simp [setAt], rfl, S1.f3.arena.expr_valid_ne0 _ htyV1, B1, S1, ArenaMono.refl S1.f3.arena, htyV1, by rw [heD]; exact hTypC⟩

theorem inferTypeComplete_mdata_miss_mono_allKernelEnv
    {m g env l1 e1 l2 e2 dRem} (S : CompleteState m g env) (B : ArenaBudget m g l1 e1 dRem) {e : UInt32} {inner : VExpr}
    (heV : S.f3.arena.exprValid e) (heD : S.f3.arena.denoteExpr e = .mdata inner)
    (hMiss : m.read32 (inferCacheSlotAddr e) ≠ e ∨ m.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨ cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = false)
    (hInner : ∀ (m1 : ByteMem) (_B1 : ArenaBudget m1 g l1 e1 dRem) (S1 : CompleteState m1 g env), ArenaMono S.f3.arena S1.f3.arena →
      ∃ ty : UInt32, ty ≠ 0 ∧ ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [m.read32 (exprAddr e + 4)], g, m1, []⟩) body.instrs
          (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
            ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S1.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid ty ∧ Spec.HasType env [] inner (S2.f3.arena.denoteExpr ty)))) :
    ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => ∃ ty : UInt32, ty ≠ 0 ∧ st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid ty ∧ Spec.HasType env [] (.mdata inner) (S2.f3.arena.denoteExpr ty))) := by
  have hspec := S.f3.arena.expr_node_spec e heV; rw [heD] at hspec; obtain ⟨htag, _, _⟩ := hspec
  have h244 : allKernelEnv FuncId.infer_type = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := subVertical_allKernelEnv.get (by decide) rfl
  have htr := infer_type_miss_dispatch_mono subVertical_allKernelEnv S B heV (by rw [htag]; decide) hMiss (l2 := l2) (e2 := e2) ?_
  · obtain ⟨body, hdec, hT⟩ := htr; exact ⟨body, hdec, fun st hst => wp_conseq (hT st hst) (by rintro c st' ⟨hc, ty, hty0, hstk, B2, S2, hM, hV, hTp⟩; rw [heD] at hTp; exact ⟨hc, ty, hty0, hstk, B2, S2, hM, hV, hTp⟩)⟩
  · intro m1 B1 S1 litNatB litStrB projB hMono1 _ _; obtain ⟨ty, hty0, bodyI, hdecI, htrI⟩ := hInner m1 B1 S1 hMono1; unfold inferTypeDispatch inferTypeMdataBranch
    repeat (first | apply wp_localGet | apply wp_i32Const | apply wp_i32Eq | (wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, htag]; apply wp_ifElse_false (by decide); apply wp_nil))
    wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_true (by decide); apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h244 hdecI (by rfl) (htrI _ rfl) ?_
    rintro stI ⟨hstkI, BI, SI, hMonoI, htyV, hTypI⟩; refine ⟨[ty], by simp [hstkI, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; wasm_norm; apply wp_i32Eqz; apply wp_ifElse_false (by rw [beq_false_of_ne hty0]; rfl); apply wp_nil; apply wp_br
    exact Or.inr ⟨rfl, by simp [setAt, initLocals], by simp [setAt], rfl, hty0, BI, SI, hMonoI, htyV, by rw [heD]; exact Spec.HasType.mdata hTypI⟩

theorem inferTypeComplete_app_miss_mono_allKernelEnv
    {m g env l1 e1 l2 e2 dRem} (S : CompleteState m g env) (B : ArenaBudget m g l1 e1 dRem) {e : UInt32} {fn arg : VExpr}
    (heV : S.f3.arena.exprValid e) (heD : S.f3.arena.denoteExpr e = .app fn arg)
    (hMiss : m.read32 (inferCacheSlotAddr e) ≠ e ∨ m.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨ cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = false)
    (hApp : ∀ (m1 : ByteMem) (_B1 : ArenaBudget m1 g l1 e1 dRem) (S1 : CompleteState m1 g env), ArenaMono S.f3.arena S1.f3.arena →
      ∃ ty : UInt32, ty ≠ 0 ∧ ∃ body : FuncBody, Decode.decodeBody rawBody_chk_infer_app = some body ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m1, []⟩) body.instrs
          (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
            ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S1.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid ty ∧ Spec.HasType env [] (.app fn arg) (S2.f3.arena.denoteExpr ty)))) :
    ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => ∃ ty : UInt32, ty ≠ 0 ∧ st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid ty ∧ Spec.HasType env [] (.app fn arg) (S2.f3.arena.denoteExpr ty))) := by
  have hspec := S.f3.arena.expr_node_spec e heV; rw [heD] at hspec; obtain ⟨htag, _⟩ := hspec
  have h234 : allKernelEnv FuncId.chk_infer_app = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_app } := subVertical_allKernelEnv.get (by decide) rfl
  have htr := infer_type_miss_dispatch_mono subVertical_allKernelEnv S B heV (by rw [htag]; decide) hMiss (l2 := l2) (e2 := e2) ?_
  · obtain ⟨body, hdec, hT⟩ := htr; exact ⟨body, hdec, fun st hst => wp_conseq (hT st hst) (by rintro c st' ⟨hc, ty, hty0, hstk, B2, S2, hM, hV, hTp⟩; rw [heD] at hTp; exact ⟨hc, ty, hty0, hstk, B2, S2, hM, hV, hTp⟩)⟩
  · intro m1 B1 S1 litNatB litStrB projB hMono1 _ _; obtain ⟨ty, hty0, bodyA, hdecA, htrA⟩ := hApp m1 B1 S1 hMono1; unfold inferTypeDispatch inferTypeAppBranch
    repeat (first | apply wp_localGet | apply wp_i32Const | apply wp_i32Eq | (wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, htag]; apply wp_ifElse_false (by decide); apply wp_nil))
    wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_true (by decide); apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h234 hdecA (by rfl) (htrA _ rfl) ?_
    rintro stA ⟨hstkA, BA, SA, hMonoA, htyV, hTypA⟩; refine ⟨[ty], by simp [hstkA, takeResults], ?_⟩; apply wp_ret; exact Or.inl ⟨trivial, ty, hty0, rfl, BA, SA, hMonoA, htyV, by rw [heD]; exact hTypA⟩

theorem inferTypeComplete_binder_miss_mono_allKernelEnv
    {m g env l1 e1 l2 e2 dRem} (S : CompleteState m g env) (B : ArenaBudget m g l1 e1 dRem) {e isForall : UInt32} (heV : S.f3.arena.exprValid e)
    (htag : (isForall = 0 ∧ m.read32 (exprAddr e) = 5) ∨ (isForall = 1 ∧ m.read32 (exprAddr e) = 6))
    (hMiss : m.read32 (inferCacheSlotAddr e) ≠ e ∨ m.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨ cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = false)
    (hBind : ∀ (m1 : ByteMem) (_B1 : ArenaBudget m1 g l1 e1 dRem) (S1 : CompleteState m1 g env), ArenaMono S.f3.arena S1.f3.arena →
      ∃ ty : UInt32, ty ≠ 0 ∧ ∃ body : FuncBody, Decode.decodeBody rawBody_chk_infer_binder = some body ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e, isForall], g, m1, []⟩) body.instrs
          (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
            ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S1.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid ty ∧ Spec.HasType env [] (S.f3.arena.denoteExpr e) (S2.f3.arena.denoteExpr ty)))) :
    ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => ∃ ty : UInt32, ty ≠ 0 ∧ st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid ty ∧ Spec.HasType env [] (S.f3.arena.denoteExpr e) (S2.f3.arena.denoteExpr ty))) := by
  have h240 : allKernelEnv FuncId.chk_infer_binder = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_infer_binder } := subVertical_allKernelEnv.get (by decide) rfl
  have h241 : allKernelEnv FuncId.chk_infer_lam = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_lam } := subVertical_allKernelEnv.get (by decide) rfl
  have h242 : allKernelEnv FuncId.chk_infer_forall = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_forall } := subVertical_allKernelEnv.get (by decide) rfl
  have hge2 : 2 ≤ (m.read32 (exprAddr e)).toNat := by rcases htag with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide
  refine infer_type_miss_dispatch_mono subVertical_allKernelEnv S B heV hge2 hMiss (l2 := l2) (e2 := e2) ?_
  intro m1 B1 S1 litNatB litStrB projB hMono1 _ _; obtain ⟨ty, hty0, bodyB, hdecB, htrB⟩ := hBind m1 B1 S1 hMono1
  have hWrap : ∀ (f : UInt32), f = isForall → WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m1, []⟩) [.localGet 0, .i32Const f, .call FuncId.chk_infer_binder]
      (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
        ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S1.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid ty ∧ Spec.HasType env [] (S.f3.arena.denoteExpr e) (S2.f3.arena.denoteExpr ty))) := by
    intro f hf; subst hf; rintro _ rfl; unfold FuncPost; apply wp_localGet; apply wp_i32Const; wasm_norm
    refine wp_call h240 hdecB (by rfl) (htrB _ rfl) ?_
    rintro stB ⟨hstkB, BB, SB, hMB, hVB, hTB⟩; exact ⟨[ty], by simp [hstkB, takeResults], wp_nil ⟨Or.inl rfl, rfl, BB, SB, hMB, hVB, hTB⟩⟩
  unfold inferTypeDispatch inferTypeLamBranch inferTypePiBranch
  rcases htag with ⟨rfl, ht5⟩ | ⟨rfl, ht6⟩
  · repeat (first | apply wp_localGet | apply wp_i32Const | apply wp_i32Eq | (wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, ht5]; apply wp_ifElse_false (by decide); apply wp_nil))
    wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_true (by decide); apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h241 decode_chk_infer_lam (by rfl) (hWrap 0 rfl _ rfl) ?_
    rintro stL ⟨hstkL, BL, SL, hML, hVL, hTL⟩; refine ⟨[ty], by simp [hstkL, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; wasm_norm; apply wp_i32Eqz; apply wp_ifElse_false (by rw [beq_false_of_ne hty0]; rfl); apply wp_nil; apply wp_br
    exact Or.inr ⟨rfl, by simp [setAt, initLocals], by simp [setAt], rfl, hty0, BL, SL, hML, hVL, hTL⟩
  · repeat (first | apply wp_localGet | apply wp_i32Const | apply wp_i32Eq | (wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, ht6]; apply wp_ifElse_false (by decide); apply wp_nil))
    wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_true (by decide); apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h242 decode_chk_infer_forall (by rfl) (hWrap 1 rfl _ rfl) ?_
    rintro stL ⟨hstkL, BL, SL, hML, hVL, hTL⟩; refine ⟨[ty], by simp [hstkL, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; wasm_norm; apply wp_i32Eqz; apply wp_ifElse_false (by rw [beq_false_of_ne hty0]; rfl); apply wp_nil; apply wp_br
    exact Or.inr ⟨rfl, by simp [setAt, initLocals], by simp [setAt], rfl, hty0, BL, SL, hML, hVL, hTL⟩

end Proofs.Completeness
