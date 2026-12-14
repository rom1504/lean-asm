import Proofs.Completeness.MultiLetSpine

/-!
  `Proofs.Completeness.MultiLetComplete` — Arbitrary-depth (`n ≥ 1`) Real-Bytecode
  `$chk_infer_let` (`spec_243`, `body_chk_infer_let`) Completeness on
  `Generated.All.allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid

private theorem let_shl2_toNat {k : Nat} (hk : k < 2 ^ 20) :
    (UInt32.ofNat k <<< (2 : UInt32)).toNat = k * 4 := by
  have hkN : (UInt32.ofNat k).toNat = k := by change k % 2 ^ 32 = k; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt32.toNat_shiftLeft, hkN]; have h2 : (2 : UInt32).toNat % 32 = 2 := (by decide)
  rw [h2, Nat.shiftLeft_eq]; omega

set_option maxRecDepth 8192 in
/-- **Arbitrary-Depth (`n ≥ 1`) Real-Bytecode `$chk_infer_let` (`spec_243`) Completeness**
    on `allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
theorem chk_infer_let_n_complete_allKernelEnv
    {m g env l1 e1 l3 e3 dRem n} {nodeAt : Nat → UInt32}
    (S : CompleteState m g env) (B : ArenaBudget m g l1 e1 dRem)
    (hsp : LetSpine S.f3.arena n nodeAt)
    (hSpLo : 0x3B000000 ≤ (g 10).toNat) (hSpHi : (g 10).toNat + n * 8 ≤ 0x3BFFFFF0)
    (hSave : ∃ bodyS : FuncBody, allKernelEnv FuncId.r2_lctx_save = some { numParams := 0, numResults := 1, rawBytes := spec_115.rawBytes } ∧
      Decode.decodeBody spec_115.rawBytes = some bodyS ∧
      ∃ tok : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [], g, m, []⟩) bodyS.instrs
        (FuncPost (fun st' => st'.stack = [tok] ∧ st'.globals = g ∧ st'.mem = m)) ∧
      MultiLetContract (l3 := l3) (e3 := e3) (dRem := dRem) S tok n nodeAt) :
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [nodeAt 0], g, m, []⟩)
      body_chk_infer_let.instrs
      (FuncPost (fun st' =>
        ∃ ty : UInt32, ty ≠ 0 ∧ st'.stack = [ty] ∧
          ArenaBudget st'.mem st'.globals l3 e3 dRem ∧
          ∃ S' : CompleteState st'.mem st'.globals env,
            ArenaMono S.f3.arena S'.f3.arena ∧ S'.f3.arena.exprValid ty ∧
            Spec.HasType env [] (S.f3.arena.denoteExpr (nodeAt 0)) (S'.f3.arena.denoteExpr ty))) := by
  have h206 : allKernelEnv FuncId.chk_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := subVertical_allKernelEnv.get (by decide) rfl
  have h207 : allKernelEnv FuncId.chk_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a } := subVertical_allKernelEnv.get (by decide) rfl
  have h208 : allKernelEnv FuncId.chk_expr_b = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_b } := subVertical_allKernelEnv.get (by decide) rfl
  have h209 : allKernelEnv FuncId.chk_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_c } := subVertical_allKernelEnv.get (by decide) rfl
  have h210 : allKernelEnv FuncId.chk_expr_d = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_d } := subVertical_allKernelEnv.get (by decide) rfl
  have h212 : allKernelEnv FuncId.chk_expr_flags = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_flags } := subVertical_allKernelEnv.get (by decide) rfl
  have h235 : allKernelEnv FuncId.chk_infer_sort = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_sort } := subVertical_allKernelEnv.get (by decide) rfl
  have h236 : allKernelEnv FuncId.chk_inst_if_loose = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_inst_if_loose } := rfl
  have h237 : allKernelEnv FuncId.chk_require_def_eq_types = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_require_def_eq_types } := subVertical_allKernelEnv.get (by decide) rfl
  have h244 : allKernelEnv FuncId.infer_type = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := subVertical_allKernelEnv.get (by decide) rfl
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hmax : exprMaxEntries = 20971519 := rfl
  have h2s : (2 : UInt32) &&& 31 = 2 := by decide
  have hnB := hsp.hnBound
  have hnNat : (UInt32.ofNat n).toNat = n := by change n % 2 ^ 32 = n; exact Nat.mod_eq_of_lt (by omega)
  have hsp2Nat : (g 10 + (UInt32.ofNat n <<< (2 : UInt32))).toNat = (g 10).toNat + n * 4 := by
    rw [UInt32.toNat_add, let_shl2_toNat hnB, Nat.mod_eq_of_lt (by omega)]
  have hspEndNat : (g 10 + (UInt32.ofNat n <<< (2 : UInt32)) + (UInt32.ofNat n <<< (2 : UInt32))).toNat = (g 10).toNat + n * 8 := by
    rw [UInt32.toNat_add, hsp2Nat, let_shl2_toNat hnB, Nat.mod_eq_of_lt (by omega)]; omega
  let sp2 : UInt32 := g 10 + (UInt32.ofNat n <<< (2 : UInt32))
  obtain ⟨bodyS, h115, hdecS, tok, hTrS, hContract⟩ := hSave
  dsimp only [MultiLetContract] at hContract
  obtain ⟨DownInv, hDown0, hDownStep, hDownEnd⟩ := hContract
  rintro _ rfl; unfold body_chk_infer_let FuncPost; dsimp only
  apply wp_globalGet; apply wp_localSet; apply wp_globalGet; apply wp_localSet
  refine wp_call h115 hdecS (by rfl) (hTrS _ rfl) ?_
  rintro stS ⟨hstkS, hgS, hmS⟩; rw [hgS, hmS]; refine ⟨[tok], by rw [hstkS]; rfl, ?_⟩
  apply wp_localSet; apply wp_localGet; apply wp_localSet; apply wp_i32Const; apply wp_localSet
  -- 1. Count loop (`k = 0 .. n`)
  apply wp_block
  let cntInv : StatePred := fun s =>
    s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧ s.locals 0 = nodeAt 0 ∧ s.locals 1 = g 10 ∧
    s.locals 3 = g 6 ∧ s.locals 13 = tok ∧
    ∃ k : Nat, k ≤ n ∧ s.locals 4 = nodeAt k ∧ s.locals 5 = UInt32.ofNat k
  refine wp_loop cntInv (fun s => n - (s.locals 5).toNat) ?_ ?_
  · exact ⟨rfl, rfl, rfl, by simp [setAt, initLocals], by simp [setAt], by simp [setAt], by simp [setAt],
      0, Nat.zero_le n, by simp [setAt, initLocals], by simp [setAt]⟩
  · intro _ s ⟨⟨hgs, hms', hstks, hl0, hl1, hl3, hl13, k, hkLe, hl4, hl5⟩, hmeas⟩
    rcases s with ⟨loc, gs, ms, stks⟩; dsimp only at hgs hms' hstks hl0 hl1 hl3 hl13 hl4 hl5 hmeas
    cases hgs; cases hms'; cases hstks
    have hkNat : (UInt32.ofNat k).toNat = k := by change k % 2 ^ 32 = k; exact Nat.mod_eq_of_lt (by omega)
    apply wp_localGet; rw [hl4]
    refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' S.f3.arena (hsp.nodeValid k hkLe) 0 ⟨rfl, by decide⟩ _ rfl) ?_
    rintro stT ⟨hstkT, hgT, hmT⟩; rw [hgT, hmT]
    refine ⟨[m.read32 (exprAddr (nodeAt k) + 0)], by rw [hstkT]; rfl, ?_⟩
    apply wp_i32Const; apply wp_i32Ne
    by_cases hlt : k < n
    · have htk : m.read32 (exprAddr (nodeAt k) + 0) = 7 := by simpa using hsp.nodeTag k hlt
      rw [htk]; refine wp_brIf (fun h => by simp [boolToU32] at h) (fun _ => ?_)
      apply wp_localGet; rw [hl5]; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl4]
      refine wp_call h210 decode_chk_expr_d (by rfl) (chk_expr_field_triple' S.f3.arena (hsp.nodeValid k hkLe) 16 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stD ⟨hstkD, hgD, hmD⟩; rw [hgD, hmD]
      refine ⟨[nodeAt (k + 1)], by rw [hstkD, hsp.nodeStep k hlt]; rfl, ?_⟩
      apply wp_localSet; apply wp_br
      have hkp1 : UInt32.ofNat k + 1 = UInt32.ofNat (k + 1) := by
        apply u32_eq_of_toNat; rw [UInt32.toNat_add, hkNat]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; rfl
      have hkp1Nat : (UInt32.ofNat (k + 1)).toNat = k + 1 := by change (k + 1) % 2 ^ 32 = k + 1; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨⟨rfl, rfl, rfl, by simp [setAt, hl0], by simp [setAt, hl1], by simp [setAt, hl3], by simp [setAt, hl13],
        k + 1, hlt, by simp [setAt], by simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hkp1]⟩, ?_⟩
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hkp1, hkp1Nat]
      rw [← hmeas, hl5, hkNat]; omega
    · have hkeq : k = n := by omega
      subst k
      have hne7 : m.read32 (exprAddr (nodeAt n) + 0) ≠ 7 := by simpa using hsp.headNotLet
      refine wp_brIf (fun _ => ?_) (fun h => by
        have hbt : (m.read32 (exprAddr (nodeAt n) + 0) != 7) = true := by rw [bne_iff_ne]; exact hne7
        rw [hbt] at h; simp [boolToU32] at h)
      -- 2. Work Stack B allocation (`2 * n * 4` bytes)
      apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
      apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_i32Const; apply wp_i32GtU
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl1, hl5, h2s]
      have hnotGt : ¬((0x3BFFFFF0 : UInt32) < sp2 + (UInt32.ofNat n <<< (2 : UInt32))) := by
        rw [UInt32.lt_iff_toNat_lt, hspEndNat]; have : (0x3BFFFFF0 : UInt32).toNat = 0x3BFFFFF0 := rfl; omega
      apply wp_ifElse_false (by rw [decide_eq_false hnotGt]; decide); apply wp_nil
      apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_globalSet
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl5, h2s]
      -- 3. Inner block + Down loop (`i = 0 .. n`)
      apply wp_block
      apply wp_localGet; apply wp_localSet; apply wp_i32Const; apply wp_localSet
      apply wp_block
      let downInv : StatePred := fun sd =>
        sd.stack = [] ∧ sd.locals 1 = g 10 ∧ sd.locals 2 = sp2 ∧ sd.locals 3 = g 6 ∧
        sd.locals 5 = UInt32.ofNat n ∧ sd.locals 13 = tok ∧
        ∃ i : Nat, i ≤ n ∧ sd.locals 4 = nodeAt i ∧ sd.locals 6 = UInt32.ofNat i ∧ DownInv i sd.globals sd.mem
      refine wp_loop downInv (fun sd => n - (sd.locals 6).toNat) ?_ ?_
      · exact ⟨rfl, by simp [setAt, hl1], by simp [setAt, sp2], by simp [setAt, hl3],
          by simp [setAt, hl5], by simp [setAt, hl13],
          0, Nat.zero_le n, by simp [setAt, hl0], by simp [setAt], hDown0⟩
      · intro _ sd ⟨⟨hdstk, hdl1, hdl2, hdl3, hdl5, hdl13, i, hiLe, hdl4, hdl6, hDI⟩, hdmeas⟩
        rcases sd with ⟨dloc, dgs, dms, dstks⟩; dsimp only at hdstk hdl1 hdl2 hdl3 hdl5 hdl13 hdl4 hdl6 hDI hdmeas; cases hdstk
        have hiNat : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        apply wp_localGet; apply wp_localGet; apply wp_i32GeU; rw [hdl6, hdl5]
        by_cases hltI : i < n
        · have hnotGe : ¬(UInt32.ofNat n ≤ UInt32.ofNat i) := by rw [UInt32.le_iff_toNat_le, hnNat, hiNat]; omega
          refine wp_brIf (fun h => by simp [hnotGe, boolToU32] at h) (fun _ => ?_)
          have hiShl := let_shl2_toNat (k := i) (by omega)
          have hsp1iNat : (g 10 + (UInt32.ofNat i <<< (2 : UInt32))).toNat = (g 10).toNat + i * 4 := by
            rw [UInt32.toNat_add, hiShl, Nat.mod_eq_of_lt (by omega)]
          have hsp2iNat : (sp2 + (UInt32.ofNat i <<< (2 : UInt32))).toNat = (g 10).toNat + n * 4 + i * 4 := by
            rw [UInt32.toNat_add, hsp2Nat, hiShl, Nat.mod_eq_of_lt (by omega)]
          obtain ⟨Ad, hMonoD, hTrIL1⟩ := hDownStep i dgs dms hltI hDI
          have hcurVD := (hMonoD.1 (nodeAt i) (hsp.nodeValid i hiLe)).1
          apply wp_localGet; rw [hdl4]
          refine wp_call h208 decode_chk_expr_b (by rfl) (chk_expr_field_triple' Ad hcurVD 8 ⟨rfl, by decide⟩ _ rfl) ?_
          rintro stB ⟨hstkB, hgB, hmB⟩; rw [hgB, hmB]; refine ⟨[dms.read32 (exprAddr (nodeAt i) + 8)], by rw [hstkB]; rfl, ?_⟩
          apply wp_localGet; apply wp_localGet; rw [hdl1, hdl6]
          refine wp_call h236 Generated.Decoded.decode_chk_inst_if_loose (by rfl) (hTrIL1 _ rfl) ?_
          rintro stIL1 ⟨tyInst, hty0, hstkIL1, A1, hMono1, hTrIL2⟩; refine ⟨[tyInst], by rw [hstkIL1]; rfl, ?_⟩
          apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine wp_brIf (fun h => by rw [beq_false_of_ne hty0] at h; simp [boolToU32] at h) (fun _ => ?_)
          apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl4]
          refine wp_call h209 decode_chk_expr_c (by rfl) (chk_expr_field_triple' A1 (hMono1.1 _ (hsp.nodeValid i hiLe)).1 12 ⟨rfl, by decide⟩ _ rfl) ?_
          rintro stC ⟨hstkC, hgC, hmC⟩; rw [hgC, hmC]; refine ⟨[stIL1.mem.read32 (exprAddr (nodeAt i) + 12)], by rw [hstkC]; rfl, ?_⟩
          apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl1, hdl6]
          refine wp_call h236 Generated.Decoded.decode_chk_inst_if_loose (by rfl) (hTrIL2 _ rfl) ?_
          rintro stIL2 ⟨valInst, hval0, hstkIL2, hg41, hTrSort⟩; refine ⟨[valInst], by rw [hstkIL2]; rfl, ?_⟩
          apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine wp_brIf (fun h => by rw [beq_false_of_ne hval0] at h; simp [boolToU32] at h) (fun _ => ?_)
          apply wp_globalGet; apply wp_i32Eqz; rw [hg41]; apply wp_ifElse_true (by decide)
          apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          refine wp_call h235 VerticalF2.decode_chk_infer_sort (by rfl) (hTrSort _ rfl) ?_
          rintro st1 ⟨uLvl, hstk1, huNN, bodyI, hdecI, hTrVal⟩; refine ⟨[uLvl], by rw [hstk1]; rfl, ?_⟩
          apply wp_i32Const; apply wp_i32LtS
          refine wp_brIf (fun h => by have h0 : toInt32 0 = 0 := rfl; rw [h0] at h; simp [huNN, boolToU32] at h) (fun _ => ?_)
          apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine wp_call h244 hdecI (by rfl) (hTrVal _ rfl) ?_
          rintro st2 ⟨valTy, hvalTy0, hstk2, hTrReq⟩; refine ⟨[valTy], by rw [hstk2]; rfl, ?_⟩
          apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine wp_brIf (fun h => by rw [beq_false_of_ne hvalTy0] at h; simp [boolToU32] at h) (fun _ => ?_)
          apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          refine wp_call h237 Generated.Decoded.decode_chk_require_def_eq_types (by rfl) (hTrReq _ rfl) ?_
          rintro st3 ⟨ok, hok0, hstk3, A3, hMono3, bodyP, h111, hdecP, hTrP⟩; refine ⟨[ok], by rw [hstk3]; rfl, ?_⟩
          apply wp_i32Eqz
          refine wp_brIf (fun h => by rw [beq_false_of_ne hok0] at h; simp [boolToU32] at h) (fun _ => ?_)
          apply wp_nil
          apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl4]
          refine wp_call h207 decode_chk_expr_a (by rfl) (chk_expr_field_triple' A3 (hMono3.1 _ (hsp.nodeValid i hiLe)).1 4 ⟨rfl, by decide⟩ _ rfl) ?_
          rintro stA ⟨hstkA, hgA, hmA⟩; rw [hgA, hmA]; refine ⟨[st3.mem.read32 (exprAddr (nodeAt i) + 4)], by rw [hstkA]; rfl, ?_⟩
          apply wp_localGet; apply wp_localGet; apply wp_i32Const
          simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          refine wp_call h111 hdecP (by rfl) (hTrP _ rfl) ?_
          rintro st4 ⟨fid, hfid0, hstk4, bodyFv, h65, hdecFv, hTrFv⟩; refine ⟨[fid], by rw [hstk4]; rfl, ?_⟩
          apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine wp_brIf (fun h => by rw [beq_false_of_ne hfid0] at h; simp [boolToU32] at h) (fun _ => ?_)
          apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localGet
          simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl1, hdl6, h2s]
          refine wp_call h65 hdecFv (by rfl) (hTrFv _ rfl) ?_
          rintro st5 ⟨fvE, hstk5, hsz5, hbody5, hAfterStore⟩; refine ⟨[fvE], by rw [hstk5]; rfl, ?_⟩
          apply wp_i32Store0 (by omega); intro mW1 hmW1; have hszW1 := ByteMem.store32_sizeBytes hmW1
          apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localGet
          simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl2, hdl6, h2s]
          apply wp_i32Store0 (by rw [hszW1]; omega); intro mW2 hmW2; have hszW2 := ByteMem.store32_sizeBytes hmW2
          have hrW2_1 : mW2.read32 (g 10 + (UInt32.ofNat i <<< (2 : UInt32))) = fvE := by
            have hdisj : ∀ b : UInt32, b.toNat < 4 → mW2.read8 (g 10 + (UInt32.ofNat i <<< (2 : UInt32)) + b) =
                mW1.read8 (g 10 + (UInt32.ofNat i <<< (2 : UInt32)) + b) := fun b hb =>
              ByteMem.read8_store32_disjoint hmW2 (by omega) (Or.inl (by rw [UInt32.toNat_add, hsp1iNat, Nat.mod_eq_of_lt (by omega)]; omega))
            have hEq : mW2.read32 (g 10 + (UInt32.ofNat i <<< (2 : UInt32))) = mW1.read32 (g 10 + (UInt32.ofNat i <<< (2 : UInt32))) := by
              unfold ByteMem.read32; have h0 := hdisj 0 (by decide); simp only [UInt32.add_zero] at h0
              rw [h0, hdisj 1 (by decide), hdisj 2 (by decide), hdisj 3 (by decide)]
            rw [hEq, read32_store32_self' hmW1 (by omega)]
          have hrW2_2 : mW2.read32 (sp2 + (UInt32.ofNat i <<< (2 : UInt32))) = valInst := read32_store32_self' hmW2 (by omega)
          have hcurLt := S.f3.arena.expr_valid_lt (nodeAt i) (hsp.nodeValid i hiLe)
          have hcea := exprAddr_toNat (nodeAt i) hcurLt
          have hrBodyW2 : mW2.read32 (exprAddr (nodeAt i) + 16) = nodeAt (i + 1) := by
            have h16 : (exprAddr (nodeAt i) + 16).toNat = 0x06800000 + (nodeAt i).toNat * 32 + 16 := by
              rw [UInt32.toNat_add, hcea]; have : (16 : UInt32).toNat = 16 := rfl; omega
            have hdisj : ∀ b : UInt32, b.toNat < 4 → mW2.read8 (exprAddr (nodeAt i) + 16 + b) = st5.mem.read8 (exprAddr (nodeAt i) + 16 + b) := fun b hb => by
              rw [ByteMem.read8_store32_disjoint hmW2 (by omega) (Or.inl (by rw [UInt32.toNat_add, h16, Nat.mod_eq_of_lt (by omega)]; omega)),
                  ByteMem.read8_store32_disjoint hmW1 (by omega) (Or.inl (by rw [UInt32.toNat_add, h16, Nat.mod_eq_of_lt (by omega)]; omega))]
            have hEq : mW2.read32 (exprAddr (nodeAt i) + 16) = st5.mem.read32 (exprAddr (nodeAt i) + 16) := by
              unfold ByteMem.read32; have h0 := hdisj 0 (by decide); simp only [UInt32.add_zero] at h0
              rw [h0, hdisj 1 (by decide), hdisj 2 (by decide), hdisj 3 (by decide)]
            rw [hEq, hbody5]
          have hTrD : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [nodeAt i], st5.globals, mW2, []⟩)
              (exprFieldInstrs 0x06800010)
              (FuncPost (fun st' => st'.stack = [nodeAt (i + 1)] ∧ st'.globals = st5.globals ∧ st'.mem = mW2)) := by
            rintro _ rfl; unfold exprFieldInstrs FuncPost; apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
            simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
            have h5s : (5 : UInt32) &&& 31 = 5 := by decide
            have hEqD : (0x06800010 : UInt32) + nodeAt i <<< (5 &&& 31) = exprAddr (nodeAt i) + 16 := by
              rw [h5s]; apply u32_eq_of_toNat
              have hsh : (nodeAt i <<< 5).toNat = (nodeAt i).toNat * 32 := by
                rw [UInt32.toNat_shiftLeft]; have : (5 : UInt32).toNat % 32 = 5 := by decide
                rw [this, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
              rw [UInt32.toNat_add, UInt32.toNat_add, hsh, hcea]
              have h16n : (16 : UInt32).toNat = 16 := rfl; have hb : (0x06800010 : UInt32).toNat = 0x06800010 := rfl
              rw [h16n, hb, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            rw [hEqD]; have h16n : (16 : UInt32).toNat = 16 := rfl
            apply wp_i32Load0 (by rw [UInt32.toNat_add, hcea, h16n, Nat.mod_eq_of_lt (by omega), hszW2, hszW1]; omega); apply wp_nil
            exact ⟨Or.inl rfl, by rw [hrBodyW2], rfl, rfl⟩
          apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl4]
          refine wp_call h210 decode_chk_expr_d (by rfl) (hTrD _ rfl) ?_
          rintro stD ⟨hstkD, hgD, hmD⟩; rw [hgD, hmD]; refine ⟨[nodeAt (i + 1)], by rw [hstkD]; rfl, ?_⟩
          apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet; apply wp_br
          have hip1 : UInt32.ofNat i + 1 = UInt32.ofNat (i + 1) := by
            apply u32_eq_of_toNat; rw [UInt32.toNat_add, hiNat]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; rfl
          have hip1Nat : (UInt32.ofNat (i + 1)).toNat = i + 1 := by change (i + 1) % 2 ^ 32 = i + 1; exact Nat.mod_eq_of_lt (by omega)
          refine ⟨⟨rfl, by simp [setAt, hdl1], by simp [setAt, hdl2], by simp [setAt, hdl3], by simp [setAt, hdl5], by simp [setAt, hdl13],
            i + 1, hltI, by simp [setAt],
            by simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl6, hip1],
            hAfterStore mW2 (by rw [hszW2, hszW1]) hrW2_1 hrW2_2⟩, ?_⟩
          simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl6, hip1, hip1Nat]
          rw [← hdmeas, hdl6, hiNat]; omega
        · -- 4. Down loop exit (`i = n`): body inference + lctx restore + up-loop (`n .. 0`)!
          have hieq : i = n := by omega
          subst i
          refine wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32] at h)
          apply wp_localGet; apply wp_localGet; apply wp_localGet; rw [hdl4, hdl1, hdl5]
          refine wp_call h236 Generated.Decoded.decode_chk_inst_if_loose (by rfl) (hDownEnd dgs dms hDI _ rfl) ?_
          rintro st6 ⟨bodyInst, hbi0, hstk6, bodyI, hdecI, hTrBody⟩; refine ⟨[bodyInst], by rw [hstk6]; rfl, ?_⟩
          apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine wp_brIf (fun h => by rw [beq_false_of_ne hbi0] at h; simp [boolToU32] at h) (fun _ => ?_)
          apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine wp_call h244 hdecI (by rfl) (hTrBody _ rfl) ?_
          rintro st7 ⟨bodyTy, hbt0, hstk7, bodyR, h116, hdecR, hTrR⟩; refine ⟨[bodyTy], by rw [hstk7]; rfl, ?_⟩
          apply wp_localSet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl3, B.lctxEmpty]
          apply wp_globalSet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl13]
          refine wp_call h116 hdecR (by rfl) (hTrR _ rfl) ?_
          rintro st8 ⟨_, hUpC⟩; refine ⟨[], by simp [takeResults], ?_⟩
          dsimp only [MultiLetUpContract] at hUpC
          obtain ⟨UpInv, hUp0, hUpStep, hUpEnd⟩ := hUpC
          apply wp_localGet; apply wp_i32Eqz; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine wp_brIf (fun h => by rw [beq_false_of_ne hbt0] at h; simp [boolToU32] at h) (fun _ => ?_)
          apply wp_localGet; apply wp_localSet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl5]
          -- 5. Up loop (`j = n .. 0`, with early exit on `has_fvar = 0`)
          apply wp_block
          let upInv : StatePred := fun su =>
            su.stack = [] ∧ su.locals 1 = g 10 ∧ su.locals 2 = sp2 ∧ su.locals 13 = tok ∧
            ∃ j : Nat, j ≤ n ∧ su.locals 6 = UInt32.ofNat j ∧ UpInv j (su.locals 11) su.globals su.mem
          refine wp_loop upInv (fun su => (su.locals 6).toNat) ?_ ?_
          · exact ⟨rfl, by simp [setAt, hdl1], by simp [setAt, hdl2], by simp [setAt, hdl13],
              n, Nat.le_refl n, by simp [setAt], by simp [setAt, hUp0]⟩
          · intro _ su ⟨⟨hustk, hul1, hul2, hul13, j, hjLe, hul6, hUI⟩, humeas⟩
            rcases su with ⟨uloc, ugs, ums, ustks⟩; dsimp only at hustk hul1 hul2 hul13 hul6 hUI humeas; cases hustk
            have hjNat : (UInt32.ofNat j).toNat = j := by change j % 2 ^ 32 = j; exact Nat.mod_eq_of_lt (by omega)
            apply wp_localGet; rw [hul6]; apply wp_i32Eqz
            cases j with
            | zero =>
              refine wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32] at h)
              obtain ⟨hres0, B3, S3, hMono3, hresV3, hTyp3, hTrR3⟩ := hUpEnd (uloc 11) ugs ums hUI
              apply wp_localGet; rw [hul13]
              refine wp_call h116 hdecR (by rfl) (hTrR3 _ rfl) ?_
              rintro st9 ⟨_, hg9, hm9⟩; rw [hg9, hm9]; refine ⟨[], by simp [takeResults], ?_⟩
              apply wp_localGet; rw [hul1]; apply wp_globalSet; apply wp_localGet; apply wp_ret
              have B3' : ArenaBudget ums (setAt ugs 10 (g 10)) l3 e3 dRem :=
                arenaBudget_of_workStackB_mod B3 rfl (fun k hk => by dsimp [setAt]; rw [beq_false_of_ne hk]; rfl) (fun _ _ => rfl)
              obtain ⟨S3', hMono3'⟩ := completeState_of_workStackB_mod (g' := setAt ugs 10 (g 10)) S3 B3 rfl
                (fun k hk => by dsimp [setAt]; rw [beq_false_of_ne hk]; rfl) (fun _ _ => rfl)
              obtain ⟨hresV3', hresD3'⟩ := hMono3'.1 (uloc 11) hresV3
              exact ⟨Or.inr trivial, uloc 11, hres0, rfl, B3', S3', hMono3.trans hMono3', hresV3', by rw [hresD3']; exact hTyp3⟩
            | succ j' =>
              have hjNe : UInt32.ofNat (j' + 1) ≠ 0 := by
                intro h; have := congrArg UInt32.toNat h; rw [hjNat] at this; have h0 : (0 : UInt32).toNat = 0 := rfl; rw [h0] at this; omega
              refine wp_brIf (fun h => by rw [beq_false_of_ne hjNe] at h; simp [boolToU32] at h) (fun _ => ?_)
              obtain ⟨Au, _, haccV, hNoFv, hHasFv⟩ := hUpStep j' (uloc 11) ugs ums (by omega) hUI
              apply wp_localGet
              refine wp_call h212 decode_chk_expr_flags (by rfl) (chk_expr_field28_triple Au haccV 28 ⟨rfl, by decide⟩ _ rfl) ?_
              rintro stFl ⟨hstkFl, hgFl, hmFl⟩; rw [hgFl, hmFl]
              refine ⟨[ums.read32 (exprAddr (uloc 11) + 28)], by rw [hstkFl]; rfl, ?_⟩
              apply wp_i32Const; apply wp_i32And; apply wp_i32Eqz
              by_cases hfvBit : (ums.read32 (exprAddr (uloc 11) + 28) &&& 1) = 0
              · refine wp_brIf (fun _ => ?_) (fun h => by rw [hfvBit] at h; simp [boolToU32] at h)
                obtain ⟨hacc0, B2, S2, hMono2, haccV2, hTypNoFv, hTrR2⟩ := hNoFv hfvBit
                apply wp_localGet; rw [hul13]
                refine wp_call h116 hdecR (by rfl) (hTrR2 _ rfl) ?_
                rintro st9 ⟨_, hg9, hm9⟩; rw [hg9, hm9]; refine ⟨[], by simp [takeResults], ?_⟩
                apply wp_localGet; rw [hul1]; apply wp_globalSet; apply wp_localGet; apply wp_ret
                have B2' : ArenaBudget ums (setAt ugs 10 (g 10)) l3 e3 dRem :=
                  arenaBudget_of_workStackB_mod B2 rfl (fun k hk => by dsimp [setAt]; rw [beq_false_of_ne hk]; rfl) (fun _ _ => rfl)
                obtain ⟨S2', hMono2'⟩ := completeState_of_workStackB_mod (g' := setAt ugs 10 (g 10)) S2 B2 rfl
                  (fun k hk => by dsimp [setAt]; rw [beq_false_of_ne hk]; rfl) (fun _ _ => rfl)
                obtain ⟨haccV2', haccD2'⟩ := hMono2'.1 (uloc 11) haccV2
                exact ⟨Or.inr trivial, uloc 11, hacc0, rfl, B2', S2', hMono2.trans hMono2', haccV2', by rw [haccD2']; exact hTypNoFv⟩
              · refine wp_brIf (fun h => by rw [beq_false_of_ne hfvBit] at h; simp [boolToU32] at h) (fun _ => ?_)
                obtain ⟨hfvV, bodyAbs, h75, hdecAbs, hTrAbs⟩ := hHasFv hfvBit
                have hjSub : UInt32.ofNat (j' + 1) - 1 = UInt32.ofNat j' := by
                  apply u32_eq_of_toNat; rw [UInt32.toNat_sub, hjNat]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]
                  change (2 ^ 32 - 1 + (j' + 1)) % 2 ^ 32 = j' % 2 ^ 32; omega
                have hj'Nat : (UInt32.ofNat j').toNat = j' := by change j' % 2 ^ 32 = j'; exact Nat.mod_eq_of_lt (by omega)
                have hjShl := let_shl2_toNat (k := j') (by omega)
                have hsp1jNat : (g 10 + (UInt32.ofNat j' <<< (2 : UInt32))).toNat = (g 10).toNat + j' * 4 := by
                  rw [UInt32.toNat_add, hjShl, Nat.mod_eq_of_lt (by omega)]
                have hsp2jNat : (sp2 + (UInt32.ofNat j' <<< (2 : UInt32))).toNat = (g 10).toNat + n * 4 + j' * 4 := by
                  rw [UInt32.toNat_add, hsp2Nat, hjShl, Nat.mod_eq_of_lt (by omega)]
                have hszU := Au.mem_size
                apply wp_localGet; rw [hul6]; apply wp_i32Const; apply wp_i32Sub; rw [hjSub]; apply wp_localSet
                apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
                simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hul1, h2s]
                apply wp_i32Load0 (by omega)
                refine wp_call h207 decode_chk_expr_a (by rfl) (chk_expr_field_triple' Au hfvV 4 ⟨rfl, by decide⟩ _ rfl) ?_
                rintro stFa ⟨hstkFa, hgFa, hmFa⟩; rw [hgFa, hmFa]
                refine ⟨[ums.read32 (exprAddr (ums.read32 (g 10 + (UInt32.ofNat j' <<< (2 : UInt32)))) + 4)], by rw [hstkFa]; rfl, ?_⟩
                apply wp_localSet
                apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
                simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hul2, h2s]
                apply wp_i32Load0 (by omega); apply wp_localSet
                apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                refine wp_call h75 hdecAbs (by rfl) (hTrAbs _ rfl) ?_
                rintro stA ⟨absE, hstkA, bodyInst1, h77, hdecInst1, hTrInst1⟩; refine ⟨[absE], by rw [hstkA]; rfl, ?_⟩
                apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
                refine wp_call h77 hdecInst1 (by rfl) (hTrInst1 _ rfl) ?_
                rintro stB ⟨res, hstkB, hUI'⟩; refine ⟨[res], by rw [hstkB]; rfl, ?_⟩
                apply wp_localSet; apply wp_br
                refine ⟨⟨rfl, by simp [setAt, hul1], by simp [setAt, hul2], by simp [setAt, hul13], j', by omega, by simp [setAt], by simp [setAt, hUI']⟩, ?_⟩
                simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hj'Nat]
                rw [← humeas, hul6, hjNat]; omega

end Proofs.Completeness
