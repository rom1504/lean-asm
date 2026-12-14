import Proofs.Completeness.FusedDeclPairComplete
import Proofs.Completeness.DefEqComplete

/-! `Proofs.Completeness.MultiFusedDeclPairComplete` — Multi-Binder (`n ≥ 1`) Spine Completeness
    for `$chk_count_lam_forall` and fused `(Lam, ForallE)` `$chk_verify_decl_pair` (`spec_247`, 391 bytes). -/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc Proofs.InitValid Proofs.WhnfDefEqSound

/-- Witness that `(valAt 0, typeAt 0)` peels `n` consecutive `(Lam, ForallE)` binder pairs. -/
structure LamForallSpine {m g env lctx} (A : ArenaValid m g env lctx)
    (n : Nat) (valAt typeAt : Nat → UInt32) : Prop where
  valValid : ∀ k ≤ n, A.exprValid (valAt k)
  typeValid : ∀ k ≤ n, A.exprValid (typeAt k)
  valLam : ∀ k < n, m.read32 (exprAddr (valAt k)) = 5
  typeForall : ∀ k < n, m.read32 (exprAddr (typeAt k)) = 6
  valStep : ∀ k < n, valAt (k + 1) = m.read32 (exprAddr (valAt k) + 12)
  typeStep : ∀ k < n, typeAt (k + 1) = m.read32 (exprAddr (typeAt k) + 12)
  stopNotPair : m.read32 (exprAddr (valAt n)) ≠ 5 ∨ m.read32 (exprAddr (typeAt n)) ≠ 6

/-- **Real-Bytecode `$chk_count_lam_forall` Arbitrary-Depth (`n ≥ 0`) Triple**:
    returns `[UInt32.ofNat n]` with zero writes by `wp_loop` with measure `n - k`. -/
theorem chk_count_lam_forall_n_triple
    {envM : ModuleEnv} (hsub : SubVerticalNonTyping envM)
    {m g env lctx} (A : ArenaValid m g env lctx) {n : Nat} {valAt typeAt : Nat → UInt32}
    (hnLt : n < 2 ^ 30) (hsp : LamForallSpine A n valAt typeAt) :
    WasmTriple envM (fun st => st = ⟨initLocals [valAt 0, typeAt 0], g, m, []⟩) chkCountLamForallInstrs
      (FuncPost (fun st' => st'.stack = [UInt32.ofNat n] ∧ st'.globals = g ∧ st'.mem = m)) := by
  have h206 : envM FuncId.chk_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := hsub.get (by decide) rfl
  have h209 : envM FuncId.chk_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_c } := hsub.get (by decide) rfl
  rintro _ rfl; unfold chkCountLamForallInstrs chkCountLamForallLoop FuncPost
  let Inv : ByteState → Prop := fun s =>
    s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧
    ∃ k ≤ n, s.locals 0 = valAt k ∧ s.locals 1 = typeAt k ∧ s.locals 2 = UInt32.ofNat k
  let Meas : ByteState → Nat := fun s => n - (s.locals 2).toNat
  apply wp_block
  refine wp_loop Inv Meas ⟨rfl, rfl, rfl, 0, Nat.zero_le n, rfl, rfl, rfl⟩ ?_
  intro _ s ⟨⟨hg, hm, hstk, k, hkLe, hl0, hl1, hl2⟩, hmeas⟩
  cases s with | mk sl sg sm ss =>
  dsimp only at hg hm hstk hl0 hl1 hl2 hmeas; cases hg; cases hm; cases hstk
  have hkToNat : (UInt32.ofNat k).toNat = k := by change k % 2 ^ 32 = k; exact Nat.mod_eq_of_lt (by omega)
  apply wp_localGet; rw [hl0]
  refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' A (hsp.valValid k hkLe) 0 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hg1, hm1]; refine ⟨[m.read32 (exprAddr (valAt k) + 0)], by rw [hstk1]; rfl, ?_⟩
  apply wp_i32Const; apply wp_i32Ne; apply wp_localGet; rw [hl1]
  refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' A (hsp.typeValid k hkLe) 0 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro st2 ⟨hstk2, hg2, hm2⟩; rw [hg2, hm2]; refine ⟨[m.read32 (exprAddr (typeAt k) + 0)], by rw [hstk2]; rfl, ?_⟩
  apply wp_i32Const; apply wp_i32Ne; apply wp_i32Or
  by_cases hlt : k < n
  · have h5 : m.read32 (exprAddr (valAt k) + 0) = 5 := by simpa using hsp.valLam k hlt
    have h6 : m.read32 (exprAddr (typeAt k) + 0) = 6 := by simpa using hsp.typeForall k hlt
    rw [h5, h6]; apply wp_brIf (fun h => by cases h); intro _
    apply wp_localGet; rw [hl2]; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0]
    refine wp_call h209 decode_chk_expr_c (by rfl) (chk_expr_field_triple' A (hsp.valValid k hkLe) 12 ⟨rfl, by decide⟩ _ rfl) ?_
    rintro st3 ⟨hstk3, hg3, hm3⟩; rw [hg3, hm3]; refine ⟨[m.read32 (exprAddr (valAt k) + 12)], by rw [hstk3]; rfl, ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl1]
    refine wp_call h209 decode_chk_expr_c (by rfl) (chk_expr_field_triple' A (hsp.typeValid k hkLe) 12 ⟨rfl, by decide⟩ _ rfl) ?_
    rintro st4 ⟨hstk4, hg4, hm4⟩; rw [hg4, hm4]; refine ⟨[m.read32 (exprAddr (typeAt k) + 12)], by rw [hstk4]; rfl, ?_⟩
    apply wp_localSet; apply wp_br
    have hkp1 : UInt32.ofNat k + 1 = UInt32.ofNat (k + 1) := by
      apply u32_eq_of_toNat; rw [UInt32.toNat_add, hkToNat]; have : (1 : UInt32).toNat = 1 := rfl
      rw [this]; change (k + 1) % 2 ^ 32 = (k + 1) % 2 ^ 32; rfl
    have hkp1Nat : (UInt32.ofNat (k + 1)).toNat = k + 1 := by change (k + 1) % 2 ^ 32 = k + 1; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨⟨rfl, rfl, rfl, k + 1, by omega, by simp [setAt, hsp.valStep k hlt], by simp [setAt, hsp.typeStep k hlt],
      by simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hkp1]⟩, ?_⟩
    dsimp only [Meas] at hmeas ⊢; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hkp1, hkp1Nat, hl2, hkToNat] at hmeas ⊢; omega
  · have hkeq : k = n := by omega
    subst hkeq
    have hcond : ((boolToU32 (m.read32 (exprAddr (valAt k) + 0) != 5) ||| boolToU32 (m.read32 (exprAddr (typeAt k) + 0) != 6)) != 0) = true := by
      simp only [UInt32.add_zero]
      rcases hsp.stopNotPair with h | h
      · rw [show (m.read32 (exprAddr (valAt k)) != 5) = true by simp [bne_iff_ne]; exact h]; cases (m.read32 (exprAddr (typeAt k)) != 6) <;> decide
      · rw [show (m.read32 (exprAddr (typeAt k)) != 6) = true by simp [bne_iff_ne]; exact h]; cases (m.read32 (exprAddr (valAt k)) != 5) <;> decide
    apply wp_brIf (fun _ => by apply wp_localGet; rw [hl2]; apply wp_nil; exact ⟨Or.inl rfl, rfl, rfl, rfl⟩)
      (fun h => by rw [hcond] at h; cases h)

-- =============================================================================
-- 2. Multi-Binder (`n ≥ 1`) Fused Peeling Loop Completeness for `$chk_verify_decl_pair`
-- =============================================================================

/-- Post-loop continuation contract for `n`-binder fused `$chk_verify_decl_pair` (`spec_247`). -/
def FusedPostBodyN {m g env} {l2 e2 dRem : Nat}
    (S : CompleteState m g env) (n : Nat) (valTail typeTail sp reqProp tok : UInt32)
    (gIn : Nat → UInt32) (mIn : ByteMem) : Prop :=
  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [typeTail, sp, UInt32.ofNat n], gIn, mIn, []⟩)
    body_chk_inst_if_loose.instrs
    (FuncPost (fun stT => ∃ curT : UInt32, curT ≠ 0 ∧ stT.stack = [curT] ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [curT], stT.globals, stT.mem, []⟩) chkInferSortInstrs
        (FuncPost (fun stS => ∃ lvl : UInt32, stS.stack = [lvl] ∧ ¬(toInt32 lvl < 0) ∧ (reqProp = 0 ∨ lvl = 0) ∧
          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [valTail, sp, UInt32.ofNat n], stS.globals, stS.mem, []⟩)
            body_chk_inst_if_loose.instrs
            (FuncPost (fun stV => ∃ curV : UInt32, curV ≠ 0 ∧ stV.stack = [curV] ∧
              ∃ bodyC : FuncBody, Decode.decodeBody rawBody_chk_check_type = some bodyC ∧
              WasmTriple allKernelEnv (fun st => st = ⟨initLocals [curV, curT], stV.globals, stV.mem, []⟩) bodyC.instrs
                (FuncPost (fun stC => ∃ ok : UInt32, ok ≠ 0 ∧ stC.stack = [ok] ∧
                  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [0, tok, sp], stC.globals, stC.mem, []⟩)
                    body_chk_lctx_cleanup.instrs
                    (FuncPost (fun stCl => stCl.stack = [] ∧ ArenaBudget stCl.mem stCl.globals l2 e2 dRem ∧
                      ∃ S2 : CompleteState stCl.mem stCl.globals env, ArenaMono S.f3.arena S2.f3.arena))))))))))

/-- Step invariant `FusedStepInv` for iteration `k ≤ n` of the fused `(Lam, ForallE)` peeling loop:
    at `k = n` it gives `FusedPostBodyN`; at `k < n` it provides the single-iteration callee
    triples (`chk_inst_if_loose`, `chk_infer_sort`, optional DefEq domain check, `r2_lctx_push`,
    `expr_mk_fvar`) advancing the invariant from `k` to `k + 1`! -/
def FusedLoopStep {m0 g0 env} {l2 e2 dRem : Nat}
    (S0 : CompleteState m0 g0 env) (n : Nat) (valAt typeAt : Nat → UInt32) (reqProp tok : UInt32)
    (InvK : Nat → (Nat → UInt32) → ByteMem → Prop) : Prop :=
  (∀ gF mF, InvK n gF mF → FusedPostBodyN (l2 := l2) (e2 := e2) (dRem := dRem) S0 n (valAt n) (typeAt n) (g0 10) reqProp tok gF mF) ∧
  (∀ k < n, ∀ gK mK, InvK k gK mK →
    ∃ AK : ArenaValid mK gK env [], ArenaMono S0.f3.arena AK ∧
    let vDom := mK.read32 (exprAddr (valAt k) + 8)
    let tDom := mK.read32 (exprAddr (typeAt k) + 8)
    let tNm := mK.read32 (exprAddr (typeAt k) + 4)
    let tBi := mK.read32 (exprAddr (typeAt k) + 16)
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tDom, g0 10, UInt32.ofNat k], gK, mK, []⟩)
      body_chk_inst_if_loose.instrs
      (FuncPost (fun stI => ∃ tDomI : UInt32, tDomI ≠ 0 ∧ stI.stack = [tDomI] ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tDomI], stI.globals, stI.mem, []⟩) chkInferSortInstrs
          (FuncPost (fun st1 => ∃ u1 : UInt32, st1.stack = [u1] ∧ ¬(toInt32 u1 < 0) ∧
            let AfterDom := fun (gD : Nat → UInt32) (mD : ByteMem) =>
              ∃ AD : ArenaValid mD gD env [], ArenaMono AK AD ∧
              mD.read32 (exprAddr (typeAt k) + 4) = tNm ∧ mD.read32 (exprAddr (typeAt k) + 16) = tBi ∧
              ∃ bodyP : FuncBody, allKernelEnv FuncId.r2_lctx_push = some { numParams := 4, numResults := 1, rawBytes := spec_111.rawBytes } ∧
              Decode.decodeBody spec_111.rawBytes = some bodyP ∧
              WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tNm, tDomI, 0, tBi], gD, mD, []⟩) bodyP.instrs
                (FuncPost (fun stP => ∃ fid : UInt32, fid ≠ 0 ∧ stP.stack = [fid] ∧
                  ∃ bodyFv : FuncBody, allKernelEnv FuncId.expr_mk_fvar = some { numParams := 1, numResults := 1, rawBytes := spec_65.rawBytes } ∧
                  Decode.decodeBody spec_65.rawBytes = some bodyFv ∧
                  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [fid], stP.globals, stP.mem, []⟩) bodyFv.instrs
                    (FuncPost (fun stF => ∃ fvE : UInt32, stF.stack = [fvE] ∧ Kernel.memSizeBytes ≤ stF.mem.sizeBytes ∧
                      ∃ AF : ArenaValid stF.mem stF.globals env [], ArenaMono AD AF ∧
                      stF.mem.read32 (exprAddr (valAt k) + 12) = valAt (k + 1) ∧
                      stF.mem.read32 (exprAddr (typeAt k) + 12) = typeAt (k + 1) ∧
                      ∀ mW : ByteMem, stF.mem.store32 (g0 10 + UInt32.ofNat k <<< 2) fvE = some mW →
                        InvK (k + 1) stF.globals mW))))
            (vDom = tDom → AfterDom st1.globals st1.mem) ∧
            (vDom ≠ tDom →
              WasmTriple allKernelEnv (fun st => st = ⟨initLocals [vDom, g0 10, UInt32.ofNat k], st1.globals, st1.mem, []⟩)
                body_chk_inst_if_loose.instrs
                (FuncPost (fun stI2 => ∃ vDomI : UInt32, vDomI ≠ 0 ∧ stI2.stack = [vDomI] ∧
                  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [vDomI], stI2.globals, stI2.mem, []⟩) chkInferSortInstrs
                    (FuncPost (fun st2 => ∃ u2 : UInt32, st2.stack = [u2] ∧ ¬(toInt32 u2 < 0) ∧
                      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [vDomI, tDomI], st2.globals, st2.mem, []⟩)
                        body_chk_require_def_eq_types.instrs
                        (FuncPost (fun st3 => ∃ okD : UInt32, okD ≠ 0 ∧ st3.stack = [okD] ∧
                          AfterDom st3.globals st3.mem))))))))))))

set_option maxRecDepth 8192 in
/-- **Multi-Binder (`n ≥ 1`) Fused `(Lam, ForallE)` Loop Completeness of `$chk_verify_decl_pair` (`spec_247`)**
    on `allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
theorem verifyPairComplete_fused_lam_forall_n_allKernelEnv
    {m g env l1 e1 l2 e2 dRem n} (S : CompleteState m g env) (B : ArenaBudget m g l1 e1 dRem)
    {valAt typeAt : Nat → UInt32} {reqProp : UInt32}
    (hnPos : 1 ≤ n) (hnLt : n < 2 ^ 20)
    (hsp : LamForallSpine S.f3.arena n valAt typeAt)
    (hSpLo : 0x3B000000 ≤ (g 10).toNat) (hSpHi : (g 10).toNat + n * 4 ≤ 0x3BFFFFF0)
    (InvK : Nat → (Nat → UInt32) → ByteMem → Prop)
    (hSave : ∃ bodyS : FuncBody, allKernelEnv FuncId.r2_lctx_save = some { numParams := 0, numResults := 1, rawBytes := spec_115.rawBytes } ∧
      Decode.decodeBody spec_115.rawBytes = some bodyS ∧
      ∃ tok : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [], setAt g 10 (g 10 + UInt32.ofNat n <<< 2), m, []⟩) bodyS.instrs
        (FuncPost (fun st' => st'.stack = [tok] ∧ st'.globals = setAt g 10 (g 10 + UInt32.ofNat n <<< 2) ∧ st'.mem = m)) ∧
      InvK 0 (setAt g 10 (g 10 + UInt32.ofNat n <<< 2)) m ∧
      FusedLoopStep (l2 := l2) (e2 := e2) (dRem := dRem) S n valAt typeAt reqProp tok InvK) :
    ∃ body : FuncBody, Decode.decodeBody rawBody_chk_verify_decl_pair = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [valAt 0, typeAt 0, reqProp], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena)) := by
  have hsub := subVertical_allKernelEnv
  have h207 : allKernelEnv FuncId.chk_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a } := hsub.get (by decide) rfl
  have h208 : allKernelEnv FuncId.chk_expr_b = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_b } := hsub.get (by decide) rfl
  have h209 : allKernelEnv FuncId.chk_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_c } := hsub.get (by decide) rfl
  have h210 : allKernelEnv FuncId.chk_expr_d = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_d } := hsub.get (by decide) rfl
  have h235 : allKernelEnv FuncId.chk_infer_sort = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_sort } := hsub.get (by decide) rfl
  have h236 : allKernelEnv FuncId.chk_inst_if_loose = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_inst_if_loose } := rfl
  have h237 : allKernelEnv FuncId.chk_require_def_eq_types = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_require_def_eq_types } := hsub.get (by decide) rfl
  have h238 : allKernelEnv FuncId.chk_count_lam_forall = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_count_lam_forall } := hsub.get (by decide) rfl
  have h239 : allKernelEnv FuncId.chk_lctx_cleanup = some { numParams := 3, numResults := 0, rawBytes := rawBody_chk_lctx_cleanup } := rfl
  have h246 : allKernelEnv FuncId.chk_check_type = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_check_type } := hsub.get (by decide) rfl
  have h36 : allKernelEnv FuncId.level_is_zero = some { numParams := 1, numResults := 1, rawBytes := rawBody_level_is_zero } := hsub.get (by decide) rfl
  have hDec36 : Decode.decodeBody rawBody_level_is_zero = some ⟨0, [.localGet 0, .i32Eqz]⟩ := rfl
  obtain ⟨bodyS, hEnvS, hDecS, tok, hSaveTr, hInv0, hStepDone, hStepNext⟩ := hSave
  have h2s : (2 : UInt32) &&& 31 = 2 := by decide
  have hnNat : (UInt32.ofNat n).toNat = n := by change n % 2 ^ 32 = n; exact Nat.mod_eq_of_lt (by omega)
  have hnNe0 : (UInt32.ofNat n == 0) = false := beq_false_of_ne (fun h => by have h0 : (0 : UInt32).toNat = 0 := rfl; have := congrArg UInt32.toNat h; rw [hnNat, h0] at this; omega)
  have hnShl : (UInt32.ofNat n <<< 2).toNat = n * 4 := by rw [UInt32.toNat_shiftLeft, hnNat]; have h2 : (2 : UInt32).toNat % 32 = 2 := (by decide); rw [h2, Nat.shiftLeft_eq]; omega
  have hspEnd : (g 10 + UInt32.ofNat n <<< 2).toNat = (g 10).toNat + n * 4 := by rw [UInt32.toNat_add, hnShl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨12, chkVerifyDeclPairInstrs⟩, decode_chk_verify_decl_pair_full, ?_⟩
  rintro _ rfl; unfold chkVerifyDeclPairInstrs chkVerifyDeclPairPrefix FuncPost; simp only [List.cons_append, List.nil_append]
  apply wp_localGet; apply wp_localGet; wasm_norm
  refine wp_call h238 decode_chk_count_lam_forall (by rfl) (chk_count_lam_forall_n_triple hsub S.f3.arena (by omega) hsp _ rfl) ?_
  rintro stC ⟨hstkC, hgC, hmC⟩; rw [hstkC, hgC, hmC]; refine ⟨[UInt32.ofNat n], rfl, ?_⟩
  apply wp_localSet; apply wp_localGet; wasm_norm; apply wp_i32Eqz
  apply wp_ifElse_false (by simp [hnNe0, boolToU32]); apply wp_nil
  apply wp_globalGet; apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl
  apply wp_i32Add; apply wp_i32Const; apply wp_i32GtU; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h2s]
  have hgtF : (boolToU32 ((0x3BFFFFF0 : UInt32) < g 10 + UInt32.ofNat n <<< 2) != 0) = false := by
    have hle : ¬((0x3BFFFFF0 : UInt32) < g 10 + UInt32.ofNat n <<< 2) := by rw [UInt32.lt_iff_toNat_lt, hspEnd]; have hhi : (0x3BFFFFF0 : UInt32).toNat = 0x3BFFFFF0 := (by decide); omega
    simp [hle, boolToU32]
  apply wp_ifElse_false hgtF; apply wp_nil; apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
  apply wp_globalSet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h2s]
  apply wp_globalGet; apply wp_localSet; rw [show setAt g 10 (g 10 + UInt32.ofNat n <<< 2) 6 = 0 by simp [setAt, B.lctxEmpty]]
  refine wp_call hEnvS hDecS (by rfl) (hSaveTr _ rfl) ?_
  rintro stSv ⟨hstkSv, hgSv, hmSv⟩; rw [hgSv, hmSv]; refine ⟨[tok], by rw [hstkSv]; rfl, ?_⟩
  apply wp_localSet; apply wp_block; apply wp_localGet; apply wp_localSet; apply wp_localGet; apply wp_localSet; apply wp_i32Const; apply wp_localSet; wasm_norm
  let Inv : ByteState → Prop := fun st =>
    st.stack = [] ∧ st.locals 0 = valAt 0 ∧ st.locals 1 = typeAt 0 ∧ st.locals 2 = reqProp ∧
    st.locals 3 = g 10 ∧ st.locals 4 = 0 ∧ st.locals 5 = tok ∧ st.locals 8 = UInt32.ofNat n ∧
    ∃ k ≤ n, st.locals 6 = valAt k ∧ st.locals 7 = typeAt k ∧ st.locals 9 = UInt32.ofNat k ∧ InvK k st.globals st.mem
  let Meas : ByteState → Nat := fun st => n - (st.locals 9).toNat
  apply wp_block
  refine wp_loop Inv Meas ⟨rfl, by simp [setAt, initLocals], by simp [setAt, initLocals], by simp [setAt, initLocals],
    by simp [setAt], by simp [setAt], by simp [setAt], by simp [setAt], 0, Nat.zero_le n, by simp [setAt],
    by simp [setAt], by simp [setAt], hInv0⟩ ?_
  intro _ s ⟨⟨hstk, hl0, hl1, hl2, hl3, hl4, hl5, hl8, k, hkLe, hl6, hl7, hl9, hInvK⟩, hmeas⟩
  cases s with | mk sl sg sm ss =>
  dsimp only at hstk hl0 hl1 hl2 hl3 hl4 hl5 hl8 hl6 hl7 hl9 hInvK hmeas; cases hstk
  have hkNat : (UInt32.ofNat k).toNat = k := by change k % 2 ^ 32 = k; exact Nat.mod_eq_of_lt (by omega)
  apply wp_localGet; apply wp_localGet; rw [hl9, hl8]; apply wp_i32GeU
  by_cases hlt : k < n
  · have hgeF : (boolToU32 (decide (UInt32.ofNat n ≤ UInt32.ofNat k)) != 0) = false := by
      have : ¬(UInt32.ofNat n ≤ UInt32.ofNat k) := by rw [UInt32.le_iff_toNat_le, hnNat, hkNat]; omega
      simp [this, boolToU32]
    apply wp_brIf (fun h => by rw [hgeF] at h; cases h); intro _
    obtain ⟨AK, hMonoK, hInstT1⟩ := hStepNext k hlt sg sm hInvK
    let vDom := sm.read32 (exprAddr (valAt k) + 8); let tDom := sm.read32 (exprAddr (typeAt k) + 8)
    let tNm := sm.read32 (exprAddr (typeAt k) + 4); let tBi := sm.read32 (exprAddr (typeAt k) + 16)
    apply wp_localGet; rw [hl6]
    refine wp_call h208 decode_chk_expr_b (by rfl) (chk_expr_field_triple' AK (hMonoK.1 _ (hsp.valValid k hkLe)).1 8 ⟨rfl, by decide⟩ _ rfl) ?_
    rintro stB1 ⟨hstkB1, hgB1, hmB1⟩; rw [hgB1, hmB1]; refine ⟨[vDom], by rw [hstkB1]; rfl, ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl7]
    refine wp_call h208 decode_chk_expr_b (by rfl) (chk_expr_field_triple' AK (hMonoK.1 _ (hsp.typeValid k hkLe)).1 8 ⟨rfl, by decide⟩ _ rfl) ?_
    rintro stB2 ⟨hstkB2, hgB2, hmB2⟩; rw [hgB2, hmB2]; refine ⟨[tDom], by rw [hstkB2]; rfl, ?_⟩
    apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_localGet
    simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl3, hl9]
    refine wp_call h236 Generated.Decoded.decode_chk_inst_if_loose (by rfl) (hInstT1 _ rfl) ?_
    rintro stI ⟨tDomI, htDomI0, hstkI, hSortT1⟩; refine ⟨[tDomI], by rw [hstkI]; rfl, ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
    apply wp_brIf (fun h => by simp [beq_false_of_ne htDomI0, boolToU32] at h); intro _
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
    refine wp_call h235 Proofs.VerticalF2.decode_chk_infer_sort (by rfl) (hSortT1 _ rfl) ?_
    rintro st1 ⟨u1, hstk1, hu1, hSame, hDiff⟩; refine ⟨[u1], by rw [hstk1]; rfl, ?_⟩
    apply wp_i32Const; apply wp_i32LtS
    have hu1F : (boolToU32 (decide (toInt32 u1 < toInt32 0)) != 0) = false := by have h0 : toInt32 0 = 0 := rfl; simp [h0, hu1, boolToU32]
    apply wp_brIf (fun h => by rw [hu1F] at h; cases h); intro _
    -- Branch on `vDom ≠ tDom`
    let domIf : List Instr := [.localGet 10, .localGet 12, .i32Ne, .ifElse .empty [
      .localGet 10, .localGet 3, .localGet 9, .call FuncId.chk_inst_if_loose, .localSet 10, .localGet 10, .i32Eqz, .brIf 3,
      .localGet 10, .call FuncId.chk_infer_sort, .i32Const 0, .i32LtS, .brIf 3,
      .localGet 10, .localGet 11, .call FuncId.chk_require_def_eq_types, .i32Eqz, .brIf 3] []]
    have hif : WasmWP allKernelEnv domIf ⟨setAt (setAt (setAt sl 10 vDom) 12 tDom) 11 tDomI, st1.globals, st1.mem, []⟩
        (fun c stD => c = .normal ∧ stD.stack = [] ∧ stD.locals 0 = valAt 0 ∧ stD.locals 1 = typeAt 0 ∧ stD.locals 2 = reqProp ∧
          stD.locals 3 = g 10 ∧ stD.locals 4 = 0 ∧ stD.locals 5 = tok ∧ stD.locals 6 = valAt k ∧ stD.locals 7 = typeAt k ∧
          stD.locals 8 = UInt32.ofNat n ∧ stD.locals 9 = UInt32.ofNat k ∧ stD.locals 11 = tDomI ∧
          (∃ AD : ArenaValid stD.mem stD.globals env [], ArenaMono AK AD ∧
            stD.mem.read32 (exprAddr (typeAt k) + 4) = tNm ∧ stD.mem.read32 (exprAddr (typeAt k) + 16) = tBi ∧
            ∃ bodyP : FuncBody, allKernelEnv FuncId.r2_lctx_push = some { numParams := 4, numResults := 1, rawBytes := spec_111.rawBytes } ∧
            Decode.decodeBody spec_111.rawBytes = some bodyP ∧
            WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tNm, tDomI, 0, tBi], stD.globals, stD.mem, []⟩) bodyP.instrs
              (FuncPost (fun stP => ∃ fid : UInt32, fid ≠ 0 ∧ stP.stack = [fid] ∧
                ∃ bodyFv : FuncBody, allKernelEnv FuncId.expr_mk_fvar = some { numParams := 1, numResults := 1, rawBytes := spec_65.rawBytes } ∧
                Decode.decodeBody spec_65.rawBytes = some bodyFv ∧
                WasmTriple allKernelEnv (fun st => st = ⟨initLocals [fid], stP.globals, stP.mem, []⟩) bodyFv.instrs
                  (FuncPost (fun stF => ∃ fvE : UInt32, stF.stack = [fvE] ∧ Kernel.memSizeBytes ≤ stF.mem.sizeBytes ∧
                    ∃ AF : ArenaValid stF.mem stF.globals env [], ArenaMono AD AF ∧
                    stF.mem.read32 (exprAddr (valAt k) + 12) = valAt (k + 1) ∧
                    stF.mem.read32 (exprAddr (typeAt k) + 12) = typeAt (k + 1) ∧
                    ∀ mW : ByteMem, stF.mem.store32 (g 10 + UInt32.ofNat k <<< 2) fvE = some mW →
                      InvK (k + 1) stF.globals mW)))))) := by
      dsimp only [domIf]; apply wp_localGet; apply wp_localGet
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Ne
      by_cases hDomEq : vDom = tDom
      · apply wp_ifElse_false (by simp [hDomEq, boolToU32]); apply wp_nil; apply wp_nil
        exact ⟨rfl, rfl, by simp [setAt, hl0], by simp [setAt, hl1], by simp [setAt, hl2], by simp [setAt, hl3],
          by simp [setAt, hl4], by simp [setAt, hl5], by simp [setAt, hl6], by simp [setAt, hl7], by simp [setAt, hl8],
          by simp [setAt, hl9], by simp [setAt], hSame hDomEq⟩
      · apply wp_ifElse_true (by simp [bne_iff_ne, hDomEq, boolToU32])
        apply wp_localGet; apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl3, hl9]
        refine wp_call h236 Generated.Decoded.decode_chk_inst_if_loose (by rfl) (hDiff hDomEq _ rfl) ?_
        rintro stI2 ⟨vDomI, hvDomI0, hstkI2, hSort2Tr⟩; refine ⟨[vDomI], by rw [hstkI2]; rfl, ?_⟩
        apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
        apply wp_brIf (fun h => by simp [beq_false_of_ne hvDomI0, boolToU32] at h); intro _
        apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
        refine wp_call h235 Proofs.VerticalF2.decode_chk_infer_sort (by rfl) (hSort2Tr _ rfl) ?_
        rintro st2 ⟨u2, hstk2, hu2, hDeqTr⟩; refine ⟨[u2], by rw [hstk2]; rfl, ?_⟩
        apply wp_i32Const; apply wp_i32LtS
        have hu2F : (boolToU32 (decide (toInt32 u2 < toInt32 0)) != 0) = false := by have h0 : toInt32 0 = 0 := rfl; simp [h0, hu2, boolToU32]
        apply wp_brIf (fun h => by rw [hu2F] at h; cases h); intro _
        apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        refine wp_call h237 Generated.Decoded.decode_chk_require_def_eq_types (by rfl) (hDeqTr _ rfl) ?_
        rintro st3 ⟨okD, hokD0, hstk3, hAfterD⟩; refine ⟨[okD], by rw [hstk3]; rfl, ?_⟩
        apply wp_i32Eqz; apply wp_brIf (fun h => by simp [beq_false_of_ne hokD0, boolToU32] at h); intro _
        apply wp_nil; apply wp_nil
        exact ⟨rfl, rfl, by simp [setAt, hl0], by simp [setAt, hl1], by simp [setAt, hl2], by simp [setAt, hl3],
          by simp [setAt, hl4], by simp [setAt, hl5], by simp [setAt, hl6], by simp [setAt, hl7], by simp [setAt, hl8],
          by simp [setAt, hl9], by simp [setAt], hAfterD⟩
    refine wp_seq (is1 := domIf) (wp_conseq hif ?_)
    rintro c ⟨slD, gD, mD, ssD⟩ ⟨rfl, hssD, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd11,
      AD, hMonoD, hNmD, hBiD, bodyP, hEnvP, hDecP, hPushTr⟩
    dsimp only at hssD hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd11; cases hssD
    apply wp_localGet; rw [hd7]
    refine wp_call h207 decode_chk_expr_a (by rfl) (chk_expr_field_triple' AD ((hMonoK.trans hMonoD).1 _ (hsp.typeValid k hkLe)).1 4 ⟨rfl, by decide⟩ _ rfl) ?_
    rintro stA ⟨hstkA, hgA, hmA⟩; rw [hgA, hmA]; refine ⟨[tNm], by rw [hstkA, hNmD]; rfl, ?_⟩
    apply wp_localGet; rw [hd11]; apply wp_i32Const; apply wp_localGet; rw [hd7]
    refine wp_call h210 decode_chk_expr_d (by rfl) (chk_expr_field_triple' AD ((hMonoK.trans hMonoD).1 _ (hsp.typeValid k hkLe)).1 16 ⟨rfl, by decide⟩ _ rfl) ?_
    rintro stD' ⟨hstkD', hgD', hmD'⟩; rw [hgD', hmD']; refine ⟨[tBi], by rw [hstkD', hBiD]; rfl, ?_⟩
    refine wp_call hEnvP hDecP (by rfl) (hPushTr _ rfl) ?_
    rintro stP ⟨fid, hfid0, hstkP, bodyFv, hEnvFv, hDecFv, hFvTr⟩; refine ⟨[fid], by rw [hstkP]; rfl, ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
    apply wp_brIf (fun h => by simp [beq_false_of_ne hfid0, boolToU32] at h); intro _
    apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
    apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hd3, hd9, h2s]
    refine wp_call hEnvFv hDecFv (by rfl) (hFvTr _ rfl) ?_
    rintro stF ⟨fvE, hstkF, hszF, AF, hMonoF, hvbF, htbF, hInvNext⟩; refine ⟨[fvE], by rw [hstkF]; rfl, ?_⟩
    have hms : Kernel.memSizeBytes = 2147483648 := rfl
    have hkShl : (UInt32.ofNat k <<< 2).toNat = k * 4 := by
      rw [UInt32.toNat_shiftLeft, hkNat]; have h2 : (2 : UInt32).toNat % 32 = 2 := (by decide); rw [h2, Nat.shiftLeft_eq]; omega
    have hslotB : (g 10 + UInt32.ofNat k <<< 2).toNat + 4 ≤ stF.mem.sizeBytes := by
      rw [UInt32.toNat_add, hkShl, Nat.mod_eq_of_lt (by omega)]; omega
    apply wp_i32Store0 hslotB; intro mW hmW
    have hszW := ByteMem.store32_sizeBytes hmW
    have hmemW : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → mW.read8 x = stF.mem.read8 x := fun x hx => by
      have hsn : (g 10 + UInt32.ofNat k <<< 2).toNat = (g 10).toNat + k * 4 := by rw [UInt32.toNat_add, hkShl, Nat.mod_eq_of_lt (by omega)]
      exact ByteMem.read8_store32_disjoint hmW (by omega) (by omega)
    have hReadCore : ∀ (addr : UInt32), 0x2C ≤ addr.toNat → addr.toNat + 4 ≤ 0x3B000000 → mW.read32 addr = stF.mem.read32 addr := fun addr ha1 ha2 => by
      have hr : ∀ j : UInt32, j.toNat < 4 → mW.read8 (addr + j) = stF.mem.read8 (addr + j) := fun j hj =>
        hmemW _ (Or.inl (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega))
      unfold ByteMem.read32; have h0 := hr 0 (by decide); simp only [UInt32.add_zero] at h0; rw [h0, hr 1 (by decide), hr 2 (by decide), hr 3 (by decide)]
    let hAFW := ArenaValid.of_whnf_scratch_mod AF hszW (fun x hx => hmemW x (by unfold WhnfScratchRegion at hx; omega)) (fun _ _ _ _ _ => rfl)
    have hMonoAll := (hMonoK.trans hMonoD).trans hMonoF
    have hvbW : mW.read32 (exprAddr (valAt k) + 12) = valAt (k + 1) := by
      have hltV := AF.expr_valid_lt _ (hMonoAll.1 _ (hsp.valValid k hkLe)).1; have hea := exprAddr_toNat _ hltV; have hmax : exprMaxEntries = 20971519 := rfl
      have h12n : (12 : UInt32).toNat = 12 := rfl
      rw [hReadCore _ (by rw [UInt32.toNat_add, hea, h12n, Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [UInt32.toNat_add, hea, h12n, Nat.mod_eq_of_lt (by omega)]; omega), hvbF]
    have htbW : mW.read32 (exprAddr (typeAt k) + 12) = typeAt (k + 1) := by
      have hltT := AF.expr_valid_lt _ (hMonoAll.1 _ (hsp.typeValid k hkLe)).1; have hea := exprAddr_toNat _ hltT; have hmax : exprMaxEntries = 20971519 := rfl
      have h12n : (12 : UInt32).toNat = 12 := rfl
      rw [hReadCore _ (by rw [UInt32.toNat_add, hea, h12n, Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [UInt32.toNat_add, hea, h12n, Nat.mod_eq_of_lt (by omega)]; omega), htbF]
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hd6]
    refine wp_call h209 decode_chk_expr_c (by rfl) (chk_expr_field_triple' hAFW (hMonoAll.1 _ (hsp.valValid k hkLe)).1 12 ⟨rfl, by decide⟩ _ rfl) ?_
    rintro stC1 ⟨hstkC1, hgC1, hmC1⟩; rw [hgC1, hmC1]; refine ⟨[valAt (k + 1)], by rw [hstkC1, hvbW]; rfl, ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hd7]
    refine wp_call h209 decode_chk_expr_c (by rfl) (chk_expr_field_triple' hAFW (hMonoAll.1 _ (hsp.typeValid k hkLe)).1 12 ⟨rfl, by decide⟩ _ rfl) ?_
    rintro stC2 ⟨hstkC2, hgC2, hmC2⟩; rw [hgC2, hmC2]; refine ⟨[typeAt (k + 1)], by rw [hstkC2, htbW]; rfl, ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hd9]
    apply wp_i32Const; apply wp_i32Add; apply wp_localSet; apply wp_br
    have hkp1 : UInt32.ofNat k + 1 = UInt32.ofNat (k + 1) := by
      apply u32_eq_of_toNat; rw [UInt32.toNat_add, hkNat]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; rfl
    have hkp1Nat : (UInt32.ofNat (k + 1)).toNat = k + 1 := by change (k + 1) % 2 ^ 32 = k + 1; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨⟨rfl, by simp [setAt, hd0], by simp [setAt, hd1], by simp [setAt, hd2], by simp [setAt, hd3],
      by simp [setAt, hd4], by simp [setAt, hd5], by simp [setAt, hd8], k + 1, by omega,
      by simp [setAt], by simp [setAt], by simp only [setAt, beq_self_eq_true, ↓reduceIte, hkp1], hInvNext mW hmW⟩, ?_⟩
    dsimp only [Meas] at hmeas ⊢; simp only [setAt, beq_self_eq_true, ↓reduceIte, hkp1, hkp1Nat, hl9, hkNat] at hmeas ⊢; omega
  · have hkeq : k = n := by omega
    subst hkeq
    apply wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32] at h)
    apply wp_localGet; apply wp_localGet; apply wp_localGet; rw [hl7, hl3, hl8]
    refine wp_call h236 Generated.Decoded.decode_chk_inst_if_loose (by rfl) (hStepDone sg sm hInvK _ rfl) ?_
    rintro stT ⟨curT, hcurT0, hstkT, hSortTr⟩; refine ⟨[curT], by rw [hstkT]; rfl, ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
    apply wp_brIf (fun h => by simp [beq_false_of_ne hcurT0, boolToU32] at h); intro _
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
    refine wp_call h235 Proofs.VerticalF2.decode_chk_infer_sort (by rfl) (hSortTr _ rfl) ?_
    rintro stS ⟨lvl, hstkS, hlvlNonneg, hReqOk, hInstV⟩; refine ⟨[lvl], by rw [hstkS]; rfl, ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32LtS
    apply wp_brIf (fun h => by have h0 : toInt32 0 = 0 := rfl; simp [h0, hlvlNonneg, boolToU32] at h); intro _
    apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl2]
    have hLvlZTr : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [lvl], stS.globals, stS.mem, []⟩) [.localGet 0, .i32Eqz]
        (FuncPost (fun st' => st'.stack = [boolToU32 (lvl == 0)] ∧ st'.globals = stS.globals ∧ st'.mem = stS.mem)) := by
      rintro _ rfl; unfold FuncPost; apply wp_localGet; wasm_norm; apply wp_i32Eqz; apply wp_nil; exact ⟨Or.inl rfl, rfl, rfl, rfl⟩
    refine wp_call h36 hDec36 (by rfl) (hLvlZTr _ rfl) ?_
    rintro stZ ⟨hstkZ, hgZ, hmZ⟩; rw [hgZ, hmZ]; refine ⟨[boolToU32 (lvl == 0)], by rw [hstkZ]; rfl, ?_⟩
    apply wp_i32Eqz; apply wp_i32And
    apply wp_ifElse_false (by rcases hReqOk with rfl | rfl <;> simp [boolToU32]); apply wp_nil
    apply wp_localGet; apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl6, hl3, hl8]
    refine wp_call h236 Generated.Decoded.decode_chk_inst_if_loose (by rfl) (hInstV _ rfl) ?_
    rintro stV ⟨curV, hcurV0, hstkV, bodyC, hDecC, hCheckTr⟩; refine ⟨[curV], by rw [hstkV]; rfl, ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
    apply wp_brIf (fun h => by simp [beq_false_of_ne hcurV0, boolToU32] at h); intro _
    apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h246 hDecC (by rfl) (hCheckTr _ rfl) ?_
    rintro stCk ⟨ok, hok0, hstkCk, hCleanTr⟩; refine ⟨[ok], by rw [hstkCk]; rfl, ?_⟩
    apply wp_i32Eqz; apply wp_brIf (fun h => by simp [beq_false_of_ne hok0, boolToU32] at h); intro _
    apply wp_localGet; apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl4, hl5, hl3]
    refine wp_call h239 Generated.Decoded.decode_chk_lctx_cleanup (by rfl) (hCleanTr _ rfl) ?_
    rintro stCl ⟨_, hB2, S2, hMono2⟩; refine ⟨[], by simp [takeResults], ?_⟩
    apply wp_i32Const; apply wp_ret; exact ⟨Or.inr trivial, rfl, hB2, S2, hMono2⟩

end Proofs.Completeness
