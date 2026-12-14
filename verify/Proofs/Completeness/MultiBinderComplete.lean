import Proofs.Completeness.MultiBinderSpine

/-!
  `Proofs.Completeness.MultiBinderComplete` — Arbitrary-depth (`n ≥ 1`) Real-Bytecode
  `$chk_infer_binder` (`spec_240`, `chkInferBinderInstrs`, 479 bytes) Completeness on
  `Generated.All.allKernelEnv` for BOTH `Lam` (`isForall = 0`, `tag = 5`) and
  `ForallE` (`isForall = 1`, `tag = 6`) under `ArenaBudget` + `ArenaMono` + `CompleteState`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.InferAppBinder

private theorem shl2_toNat {k : Nat} (hk : k < 2 ^ 20) :
    (UInt32.ofNat k <<< (2 : UInt32)).toNat = k * 4 := by
  have hkN : (UInt32.ofNat k).toNat = k := by change k % 2 ^ 32 = k; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt32.toNat_shiftLeft, hkN]; have h2 : (2 : UInt32).toNat % 32 = 2 := (by decide)
  rw [h2, Nat.shiftLeft_eq]; omega

set_option maxRecDepth 8192 in
/-- **Arbitrary-Depth (`n ≥ 1`) Real-Bytecode `$chk_infer_binder` (`spec_240`) Completeness**
    on `allKernelEnv` for BOTH `Lam` (`isForall = 0`, `tag = 5`) and `ForallE` (`isForall = 1`, `tag = 6`)
    under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
theorem chk_infer_binder_n_complete_allKernelEnv
    {m g env l1 e1 l3 e3 dRem n} {nodeAt : Nat → UInt32}
    (S : CompleteState m g env) (B : ArenaBudget m g l1 e1 dRem)
    {isForall : UInt32} (hisF : isForall = 0 ∨ isForall = 1)
    (hsp : BinderSpine S.f3.arena isForall n nodeAt)
    (hSpLo : 0x3B000000 ≤ (g 10).toNat) (hSpHi : (g 10).toNat + n * 8 ≤ 1006632944)
    (hSave : ∃ bodyS : FuncBody, allKernelEnv FuncId.r2_lctx_save = some { numParams := 0, numResults := 1, rawBytes := spec_115.rawBytes } ∧
      Decode.decodeBody spec_115.rawBytes = some bodyS ∧
      ∃ tok : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [], g, m, []⟩) bodyS.instrs
        (FuncPost (fun st' => st'.stack = [tok] ∧ st'.globals = g ∧ st'.mem = m)) ∧
      MultiBinderContract (l3 := l3) (e3 := e3) (dRem := dRem) S isForall tok n nodeAt) :
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [nodeAt 0, isForall], g, m, []⟩)
      chkInferBinderInstrs
      (FuncPost (fun st' =>
        ∃ ty : UInt32, ty ≠ 0 ∧ st'.stack = [ty] ∧
          ArenaBudget st'.mem st'.globals l3 e3 dRem ∧
          ∃ S' : CompleteState st'.mem st'.globals env,
            ArenaMono S.f3.arena S'.f3.arena ∧ S'.f3.arena.exprValid ty ∧
            Spec.HasType env [] (S.f3.arena.denoteExpr (nodeAt 0)) (S'.f3.arena.denoteExpr ty))) := by
  have h30 : allKernelEnv FuncId.level_mk_succ = some { numParams := 1, numResults := 1, rawBytes := rawBody_level_mk_succ } := subVertical_allKernelEnv.get (by decide) rfl
  have h66 : allKernelEnv FuncId.expr_mk_sort = some { numParams := 1, numResults := 1, rawBytes := rawBody_expr_mk_sort } := subVertical_allKernelEnv.get (by decide) rfl
  have h206 : allKernelEnv FuncId.chk_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := subVertical_allKernelEnv.get (by decide) rfl
  have h207 : allKernelEnv FuncId.chk_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a } := subVertical_allKernelEnv.get (by decide) rfl
  have h208 : allKernelEnv FuncId.chk_expr_b = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_b } := subVertical_allKernelEnv.get (by decide) rfl
  have h209 : allKernelEnv FuncId.chk_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_c } := subVertical_allKernelEnv.get (by decide) rfl
  have h210 : allKernelEnv FuncId.chk_expr_d = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_d } := subVertical_allKernelEnv.get (by decide) rfl
  have h226 : allKernelEnv FuncId.ensure_sort = some { numParams := 1, numResults := 1, rawBytes := rawBody_ensure_sort } := subVertical_allKernelEnv.get (by decide) rfl
  have h235 : allKernelEnv FuncId.chk_infer_sort = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_sort } := subVertical_allKernelEnv.get (by decide) rfl
  have h236 : allKernelEnv FuncId.chk_inst_if_loose = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_inst_if_loose } := rfl
  have h244 : allKernelEnv FuncId.infer_type = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := subVertical_allKernelEnv.get (by decide) rfl
  have hSelect : (if isForall = 0 then (5 : UInt32) else 6) = (if isForall = 1 then 6 else 5) := by
    rcases hisF with rfl | rfl <;> decide
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hmax : exprMaxEntries = 20971519 := rfl
  have h2s : (2 : UInt32) &&& 31 = 2 := by decide
  have hnB := hsp.hnBound
  have hnNat : (UInt32.ofNat n).toNat = n := by change n % 2 ^ 32 = n; exact Nat.mod_eq_of_lt (by omega)
  have hsp3Nat : (g 10 + (UInt32.ofNat n <<< (2 : UInt32))).toNat = (g 10).toNat + n * 4 := by
    rw [UInt32.toNat_add, shl2_toNat hnB, Nat.mod_eq_of_lt (by omega)]
  have hspEndNat : (g 10 + (UInt32.ofNat n <<< (2 : UInt32)) + (UInt32.ofNat n <<< (2 : UInt32))).toNat = (g 10).toNat + n * 8 := by
    rw [UInt32.toNat_add, hsp3Nat, shl2_toNat hnB, Nat.mod_eq_of_lt (by omega)]; omega
  let tagT : UInt32 := if isForall = 1 then 6 else 5
  let sp3 : UInt32 := g 10 + (UInt32.ofNat n <<< (2 : UInt32))
  let gW : Nat → UInt32 := setAt g 10 (sp3 + (UInt32.ofNat n <<< (2 : UInt32)))
  obtain ⟨bodyS, h115, hdecS, tok, hTrS, hContract⟩ := hSave
  dsimp only [MultiBinderContract] at hContract
  obtain ⟨DownInv, hDown0, hDownStep, hDownEnd⟩ := hContract
  rintro _ rfl; unfold chkInferBinderInstrs FuncPost
  apply wp_globalGet; apply wp_localSet; apply wp_globalGet; apply wp_localSet
  refine wp_call h115 hdecS (by rfl) (hTrS _ rfl) ?_
  rintro stS ⟨hstkS, hgS, hmS⟩; refine ⟨[tok], by rw [hstkS]; rfl, ?_⟩; rw [hgS, hmS]
  apply wp_localSet; apply wp_i32Const; apply wp_i32Const; apply wp_localGet; apply wp_select; apply wp_localSet
  apply wp_localGet; apply wp_localSet; apply wp_i32Const; apply wp_localSet
  -- 1. Count loop (`k = 0 .. n`)
  apply wp_block
  let cntInv : StatePred := fun s =>
    s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧ s.locals 0 = nodeAt 0 ∧ s.locals 1 = isForall ∧
    s.locals 2 = g 10 ∧ s.locals 4 = g 6 ∧ s.locals 8 = tagT ∧ s.locals 15 = tok ∧
    ∃ k : Nat, k ≤ n ∧ s.locals 5 = nodeAt k ∧ s.locals 6 = UInt32.ofNat k
  refine wp_loop cntInv (fun s => n - (s.locals 6).toNat) ?_ ?_
  · exact ⟨rfl, rfl, rfl, by simp [setAt, initLocals], by simp [setAt, initLocals], by simp [setAt], by simp [setAt],
      by simp [setAt, initLocals, tagT, hSelect], by simp [setAt], 0, Nat.zero_le n, by simp [setAt, initLocals], by simp [setAt]⟩
  · intro _ s ⟨⟨hgs, hms', hstks, hl0, hl1, hl2, hl4, hl8, hl15, k, hkLe, hl5, hl6⟩, hmeas⟩
    rcases s with ⟨loc, gs, ms, stks⟩; dsimp only at hgs hms' hstks hl0 hl1 hl2 hl4 hl8 hl15 hl5 hl6 hmeas
    cases hgs; cases hms'; cases hstks
    have hkNat : (UInt32.ofNat k).toNat = k := by change k % 2 ^ 32 = k; exact Nat.mod_eq_of_lt (by omega)
    apply wp_localGet; rw [hl5]
    refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' S.f3.arena (hsp.nodeValid k hkLe) 0 ⟨rfl, by decide⟩ _ rfl) ?_
    rintro stT ⟨hstkT, hgT, hmT⟩; rw [hgT, hmT]
    refine ⟨[m.read32 (exprAddr (nodeAt k) + 0)], by rw [hstkT]; rfl, ?_⟩
    apply wp_localGet; rw [hl8]; apply wp_i32Ne
    by_cases hlt : k < n
    · have htk : m.read32 (exprAddr (nodeAt k) + 0) = tagT := by simpa [tagT] using hsp.nodeTag k hlt
      rw [htk]; refine wp_brIf (fun h => by simp [boolToU32] at h) (fun _ => ?_)
      apply wp_localGet; rw [hl6]; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl5]
      refine wp_call h209 decode_chk_expr_c (by rfl) (chk_expr_field_triple' S.f3.arena (hsp.nodeValid k hkLe) 12 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stC ⟨hstkC, hgC, hmC⟩; rw [hgC, hmC]
      refine ⟨[nodeAt (k + 1)], by rw [hstkC, hsp.nodeStep k hlt]; rfl, ?_⟩
      apply wp_localSet; apply wp_br
      have hkp1 : UInt32.ofNat k + 1 = UInt32.ofNat (k + 1) := by
        apply u32_eq_of_toNat; rw [UInt32.toNat_add, hkNat]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; rfl
      have hkp1Nat : (UInt32.ofNat (k + 1)).toNat = k + 1 := by change (k + 1) % 2 ^ 32 = k + 1; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨⟨rfl, rfl, rfl, by simp [setAt, hl0], by simp [setAt, hl1], by simp [setAt, hl2], by simp [setAt, hl4],
        by simp [setAt, hl8], by simp [setAt, hl15], k + 1, hlt, by simp [setAt],
        by simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hkp1]⟩, ?_⟩
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hkp1, hkp1Nat]
      rw [← hmeas, hl6, hkNat]; omega
    · have hkeq : k = n := by omega
      subst k
      have hneT : m.read32 (exprAddr (nodeAt n) + 0) ≠ tagT := by simpa [tagT] using hsp.headNotSame
      refine wp_brIf (fun _ => ?_) (fun h => by
        have hbt : (m.read32 (exprAddr (nodeAt n) + 0) != tagT) = true := by rw [bne_iff_ne]; exact hneT
        rw [hbt] at h; simp [boolToU32] at h)
      -- 2. Work Stack B allocation (`2 * n * 4` bytes)
      apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
      apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_i32Const; apply wp_i32GtU
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl2, hl6, h2s]
      have hnotGt : ¬((1006632944 : UInt32) < sp3 + (UInt32.ofNat n <<< (2 : UInt32))) := by
        rw [UInt32.lt_iff_toNat_lt, hspEndNat]; have : (1006632944 : UInt32).toNat = 1006632944 := rfl; omega
      apply wp_ifElse_false (by rw [decide_eq_false hnotGt]; decide); apply wp_nil
      apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_globalSet
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl6, h2s]
      -- 3. Inner block + Down loop (`i = 0 .. n`)
      apply wp_block
      apply wp_localGet; apply wp_localSet; apply wp_i32Const; apply wp_localSet
      apply wp_block
      let downInv : StatePred := fun sd =>
        sd.stack = [] ∧ sd.locals 1 = isForall ∧ sd.locals 2 = g 10 ∧ sd.locals 3 = sp3 ∧
        sd.locals 4 = g 6 ∧ sd.locals 6 = UInt32.ofNat n ∧ sd.locals 15 = tok ∧
        ∃ i : Nat, i ≤ n ∧ sd.locals 5 = nodeAt i ∧ sd.locals 7 = UInt32.ofNat i ∧ DownInv i sd.globals sd.mem
      refine wp_loop downInv (fun sd => n - (sd.locals 7).toNat) ?_ ?_
      · exact ⟨rfl, by simp [setAt, hl1], by simp [setAt, hl2], by simp [setAt, sp3],
          by simp [setAt, hl4], by simp [setAt, hl6], by simp [setAt, hl15],
          0, Nat.zero_le n, by simp [setAt, hl0], by simp [setAt], hDown0⟩
      · intro _ sd ⟨⟨hdstk, hdl1, hdl2, hdl3, hdl4, hdl6, hdl15, i, hiLe, hdl5, hdl7, hDI⟩, hdmeas⟩
        rcases sd with ⟨dloc, dgs, dms, dstks⟩; dsimp only at hdstk hdl1 hdl2 hdl3 hdl4 hdl6 hdl15 hdl5 hdl7 hDI hdmeas; cases hdstk
        have hiNat : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        apply wp_localGet; apply wp_localGet; apply wp_i32GeU; rw [hdl7, hdl6]
        by_cases hltI : i < n
        · have hnotGe : ¬(UInt32.ofNat n ≤ UInt32.ofNat i) := by rw [UInt32.le_iff_toNat_le, hnNat, hiNat]; omega
          refine wp_brIf (fun h => by simp [hnotGe, boolToU32] at h) (fun _ => ?_)
          have hiShl := shl2_toNat (k := i) (by omega)
          have hsp3iNat : (sp3 + (UInt32.ofNat i <<< (2 : UInt32))).toNat = (g 10).toNat + n * 4 + i * 4 := by
            rw [UInt32.toNat_add, hsp3Nat, hiShl, Nat.mod_eq_of_lt (by omega)]
          have hsp2iNat : (g 10 + (UInt32.ofNat i <<< (2 : UInt32))).toNat = (g 10).toNat + i * 4 := by
            rw [UInt32.toNat_add, hiShl, Nat.mod_eq_of_lt (by omega)]
          obtain ⟨Ad, hMonoD, hTrIL⟩ := hDownStep i dgs dms hltI hDI
          have hcurV := (hMonoD.1 (nodeAt i) (hsp.nodeValid i hiLe)).1
          apply wp_localGet; rw [hdl5]
          refine wp_call h208 decode_chk_expr_b (by rfl) (chk_expr_field_triple' Ad hcurV 8 ⟨rfl, by decide⟩ _ rfl) ?_
          rintro stB ⟨hstkB, hgB, hmB⟩; rw [hgB, hmB]; refine ⟨[dms.read32 (exprAddr (nodeAt i) + 8)], by rw [hstkB]; rfl, ?_⟩
          apply wp_localGet; apply wp_localGet; rw [hdl2, hdl7]
          refine wp_call h236 Generated.Decoded.decode_chk_inst_if_loose (by rfl) (hTrIL _ rfl) ?_
          rintro stIL ⟨domInst, hdom0, hstkIL, hszIL, hg41IL, hSortC⟩
          refine ⟨[domInst], by rw [hstkIL]; rfl, ?_⟩
          apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine wp_brIf (fun h => by rw [beq_false_of_ne hdom0] at h; simp [boolToU32] at h) (fun _ => ?_)
          have hAfterSort := fun (mS : ByteMem) (gS : Nat → UInt32) AS hMonoS hPush (locS : Nat → UInt32) hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs9 hs15 =>
            wp_conseq (Q2 := fun c s' => match c with | .br 0 => downInv s' ∧ n - (s'.locals 7).toNat < n - i | _ => False)
              (binder_after_sort_wp (DownInv := DownInv) (mS := mS) (gS := gS) (locS := locS) (domInst := domInst)
                S hsp hltI hSpLo hSpHi AS hMonoS hPush hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs9 hs15)
              (by rintro c s' h; cases c with
                  | br m => cases m with
                    | zero => exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1,
                        i + 1, hltI, h.1.2.2.2.2.2.2.2.1, h.1.2.2.2.2.2.2.2.2.1, h.1.2.2.2.2.2.2.2.2.2⟩, h.2⟩
                    | succ _ => cases h
                  | normal | ret => cases h)
          apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl1]
          rcases hisF with rfl | rfl
          · -- `isForall = 0` (`Lam`)
            apply wp_ifElse_false (by decide)
            apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localGet
            simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl3, hdl7, hdl5, h2s]
            apply wp_i32Store0 (by omega); intro mD hmD; have hszD := ByteMem.store32_sizeBytes hmD
            have hmemD : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → mD.read8 x = stIL.mem.read8 x := fun x hx =>
              ByteMem.read8_store32_disjoint hmD (by omega) (by omega)
            have hndD : mD.read32 (sp3 + (UInt32.ofNat i <<< (2 : UInt32))) = nodeAt i := read32_store32_self' hmD (by omega)
            apply wp_globalGet; apply wp_i32Eqz; rw [hg41IL rfl]; apply wp_ifElse_true (by decide)
            apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
            refine wp_call h235 VerticalF2.decode_chk_infer_sort (by rfl) (hSortC mD hszD hmemD (fun _ => hndD) _ rfl) ?_
            rintro st1 ⟨domLvl, hstk1, hdomNN, A1, hMono1, hPush1⟩; refine ⟨[domLvl], by rw [hstk1]; rfl, ?_⟩
            apply wp_i32Const; apply wp_i32LtS
            refine wp_brIf (fun h => by have h0 : toInt32 0 = 0 := rfl; rw [h0] at h; simp [hdomNN, boolToU32] at h) (fun _ => ?_)
            apply wp_nil; apply wp_nil
            refine wp_conseq (hAfterSort st1.mem st1.globals A1 hMono1 (hPush1 st1.mem rfl (fun _ _ => rfl) (fun h => by cases h))
              (setAt dloc 9 domInst) (by simp [setAt, hdl1]) (by simp [setAt, hdl2]) (by simp [setAt, hdl3]) (by simp [setAt, hdl4])
              (by simp [setAt, hdl5]) (by simp [setAt, hdl6]) (by simp [setAt, hdl7]) (by simp [setAt]) (by simp [setAt, hdl15])) ?_
            rintro c s' h; cases c with
            | br m => cases m with | zero => exact ⟨h.1, by rw [← hdmeas, hdl7, hiNat]; exact h.2⟩ | succ _ => cases h
            | normal | ret => cases h
          · -- `isForall = 1` (`ForallE`)
            apply wp_ifElse_true (by decide)
            apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
            refine wp_call h235 VerticalF2.decode_chk_infer_sort (by rfl) (hSortC stIL.mem rfl (fun _ _ => rfl) (fun h => by cases h) _ rfl) ?_
            rintro st1 ⟨domLvl, hstk1, hdomNN, A1, hMono1, hPush1⟩; refine ⟨[domLvl], by rw [hstk1]; rfl, ?_⟩
            apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32LtS; simp only [setAt, beq_self_eq_true, ↓reduceIte]
            refine wp_brIf (fun h => by have h0 : toInt32 0 = 0 := rfl; rw [h0] at h; simp [hdomNN, boolToU32] at h) (fun _ => ?_)
            apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localGet
            simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl3, hdl7, h2s]
            have hsz1 := A1.mem_size; apply wp_i32Store0 (by omega); intro mS hmS; have hszS := ByteMem.store32_sizeBytes hmS
            have hmemS : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → mS.read8 x = st1.mem.read8 x := fun x hx =>
              ByteMem.read8_store32_disjoint hmS (by omega) (by omega)
            have hdlS : mS.read32 (sp3 + (UInt32.ofNat i <<< (2 : UInt32))) = domLvl := read32_store32_self' hmS (by omega)
            let AS : ArenaValid mS st1.globals env [] := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod A1 hszS (fun _ _ => rfl) hmemS
            have hMonoS : ArenaMono S.f3.arena AS := hMono1.trans ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩
            apply wp_nil
            refine wp_conseq (hAfterSort mS st1.globals AS hMonoS (hPush1 mS hszS hmemS (fun _ => hdlS))
              (setAt (setAt dloc 9 domInst) 10 domLvl) (by simp [setAt, hdl1]) (by simp [setAt, hdl2]) (by simp [setAt, hdl3])
              (by simp [setAt, hdl4]) (by simp [setAt, hdl5]) (by simp [setAt, hdl6]) (by simp [setAt, hdl7])
              (by simp [setAt]) (by simp [setAt, hdl15])) ?_
            rintro c s' h; cases c with
            | br m => cases m with | zero => exact ⟨h.1, by rw [← hdmeas, hdl7, hiNat]; exact h.2⟩ | succ _ => cases h
            | normal | ret => cases h
        · -- 4. Down loop exit (`i = n`): body inference + lctx restore + up-loop (`n .. 0`)!
          have hieq : i = n := by omega
          subst i
          refine wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32] at h)
          apply wp_localGet; apply wp_localGet; apply wp_localGet; rw [hdl5, hdl2, hdl6]
          refine wp_call h236 Generated.Decoded.decode_chk_inst_if_loose (by rfl) (hDownEnd dgs dms hDI _ rfl) ?_
          rintro st4 ⟨bodyInst, hbi0, hstk4, bodyI, hdecI, hTrBody⟩; refine ⟨[bodyInst], by rw [hstk4]; rfl, ?_⟩
          apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine wp_brIf (fun h => by rw [beq_false_of_ne hbi0] at h; simp [boolToU32] at h) (fun _ => ?_)
          apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine wp_call h244 hdecI (by rfl) (hTrBody _ rfl) ?_
          rintro st5 ⟨bodyTy, hbt0, hstk5, bodyR, h116, hdecR, hTrR⟩; refine ⟨[bodyTy], by rw [hstk5]; rfl, ?_⟩
          apply wp_localSet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl4, B.lctxEmpty]
          apply wp_globalSet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl15]
          refine wp_call h116 hdecR (by rfl) (hTrR _ rfl) ?_
          rintro st6 ⟨_, hUp⟩; refine ⟨[], by simp [takeResults], ?_⟩
          apply wp_localGet; apply wp_i32Eqz; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine wp_brIf (fun h => by rw [beq_false_of_ne hbt0] at h; simp [boolToU32] at h) (fun _ => ?_)
          apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl1]
          rcases hisF with rfl | rfl
          · -- 5a. `isForall = 0` (`Lam` up-loop: `r2_abstract_range` + `n`-iter `expr_mk_forall`)
            apply wp_ifElse_false (by decide)
            dsimp only [MultiBinderUpContract] at hUp; simp only [show ((0 : UInt32) = 1) = False by decide, ↓reduceIte] at hUp
            obtain ⟨bodyAbs, h136, hdecAbs, hTrAbs⟩ := hUp
            apply wp_localGet; apply wp_localGet; apply wp_localGet
            simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl4, hdl6, B.lctxEmpty]
            refine wp_call h136 hdecAbs (by rfl) (hTrAbs _ rfl) ?_
            rintro stAbs ⟨absTy, hstkAbs, LamUpInv, hLU0, hLUStep, hLUEnd⟩; refine ⟨[absTy], by rw [hstkAbs]; rfl, ?_⟩
            apply wp_localSet; apply wp_localGet; apply wp_localSet
            simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl6]
            apply wp_block
            let lamUpInv : StatePred := fun su =>
              su.stack = [] ∧ su.locals 2 = g 10 ∧ su.locals 3 = sp3 ∧
              ∃ j : Nat, j ≤ n ∧ su.locals 7 = UInt32.ofNat j ∧ LamUpInv j (su.locals 13) su.globals su.mem
            refine wp_loop lamUpInv (fun su => (su.locals 7).toNat) ?_ ?_
            · exact ⟨rfl, by simp [setAt, hdl2], by simp [setAt, hdl3], n, Nat.le_refl n, by simp [setAt], by simp [setAt, hLU0]⟩
            · intro _ su ⟨⟨hustk, hul2, hul3, j, hjLe, hul7, hLU⟩, humeas⟩
              rcases su with ⟨uloc, ugs, ums, ustks⟩; dsimp only at hustk hul2 hul3 hul7 hLU humeas; cases hustk
              have hjNat : (UInt32.ofNat j).toNat = j := by change j % 2 ^ 32 = j; exact Nat.mod_eq_of_lt (by omega)
              apply wp_localGet; rw [hul7]; apply wp_i32Eqz
              cases j with
              | zero =>
                refine wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32] at h)
                apply wp_nil; apply wp_localGet; rw [hul2]; apply wp_globalSet; apply wp_localGet; apply wp_ret
                obtain ⟨hres0, B3, S3, hMono3, hresV3, hTyp3⟩ := hLUEnd (uloc 13) ugs ums hLU
                have B3' : ArenaBudget ums (setAt ugs 10 (g 10)) l3 e3 dRem :=
                  arenaBudget_of_workStackB_mod B3 rfl (fun k hk => by dsimp [setAt]; rw [beq_false_of_ne hk]; rfl) (fun _ _ => rfl)
                obtain ⟨S3', hMono3'⟩ := completeState_of_workStackB_mod (g' := setAt ugs 10 (g 10)) S3 B3 rfl
                  (fun k hk => by dsimp [setAt]; rw [beq_false_of_ne hk]; rfl) (fun _ _ => rfl)
                obtain ⟨hresV3', hresD3'⟩ := hMono3'.1 (uloc 13) hresV3
                exact ⟨Or.inr trivial, uloc 13, hres0, rfl, B3', S3', hMono3.trans hMono3', hresV3', by rw [hresD3']; exact hTyp3⟩
              | succ j' =>
                have hjNe : UInt32.ofNat (j' + 1) ≠ 0 := by
                  intro h; have := congrArg UInt32.toNat h; rw [hjNat] at this; have h0 : (0 : UInt32).toNat = 0 := rfl; rw [h0] at this; omega
                refine wp_brIf (fun h => by rw [beq_false_of_ne hjNe] at h; simp [boolToU32] at h) (fun _ => ?_)
                have hjSub : UInt32.ofNat (j' + 1) - 1 = UInt32.ofNat j' := by
                  apply u32_eq_of_toNat; rw [UInt32.toNat_sub, hjNat]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]
                  change (2 ^ 32 - 1 + (j' + 1)) % 2 ^ 32 = j' % 2 ^ 32; omega
                have hj'Nat : (UInt32.ofNat j').toNat = j' := by change j' % 2 ^ 32 = j'; exact Nat.mod_eq_of_lt (by omega)
                have hsp3jNat : (sp3 + (UInt32.ofNat j' <<< (2 : UInt32))).toNat = (g 10).toNat + n * 4 + j' * 4 := by
                  rw [UInt32.toNat_add, hsp3Nat, shl2_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
                obtain ⟨Au, _, hndV, bodyMk, h73, hdecMk, hTrMk⟩ := hLUStep j' (uloc 13) ugs ums (by omega) hLU
                have hszU := Au.mem_size
                apply wp_localGet; rw [hul7]; apply wp_i32Const; apply wp_i32Sub; rw [hjSub]; apply wp_localSet
                apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
                simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hul3, h2s]
                apply wp_i32Load0 (by omega); apply wp_localSet
                apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
                refine wp_call h207 decode_chk_expr_a (by rfl) (chk_expr_field_triple' Au hndV 4 ⟨rfl, by decide⟩ _ rfl) ?_
                rintro stFa ⟨hstkFa, hgFa, hmFa⟩; rw [hgFa, hmFa]; refine ⟨[ums.read32 (exprAddr _ + 4)], by rw [hstkFa]; rfl, ?_⟩
                apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
                refine wp_call h208 decode_chk_expr_b (by rfl) (chk_expr_field_triple' Au hndV 8 ⟨rfl, by decide⟩ _ rfl) ?_
                rintro stFb ⟨hstkFb, hgFb, hmFb⟩; rw [hgFb, hmFb]; refine ⟨[ums.read32 (exprAddr _ + 8)], by rw [hstkFb]; rfl, ?_⟩
                apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
                refine wp_call h210 decode_chk_expr_d (by rfl) (chk_expr_field_triple' Au hndV 16 ⟨rfl, by decide⟩ _ rfl) ?_
                rintro stFd ⟨hstkFd, hgFd, hmFd⟩; rw [hgFd, hmFd]; refine ⟨[ums.read32 (exprAddr _ + 16)], by rw [hstkFd]; rfl, ?_⟩
                refine wp_call h73 hdecMk (by rfl) (hTrMk _ rfl) ?_
                rintro stR ⟨acc', hstkR, hLU'⟩; refine ⟨[acc'], by rw [hstkR]; rfl, ?_⟩
                apply wp_localSet; apply wp_br
                refine ⟨⟨rfl, by simp [setAt, hul2], by simp [setAt, hul3], j', by omega, by simp [setAt], by simp [setAt, hLU']⟩, ?_⟩
                simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hj'Nat]
                rw [← humeas, hul7, hjNat]; omega
          · -- 5b. `isForall = 1` (`ForallE` up-loop: `ensure_sort` + `n`-iter `level_is_equiv`/`level_mk_imax` + `expr_mk_sort`)
            apply wp_ifElse_true (by decide)
            dsimp only [MultiBinderUpContract] at hUp; simp only [↓reduceIte] at hUp
            apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
            refine wp_call h226 VerticalF2.decode_ensure_sort (by rfl) (hUp _ rfl) ?_
            rintro stE ⟨bodyLvl, hstkE, hblNN, PiUpInv, hPU0, hPUStep, hPUEnd⟩; refine ⟨[bodyLvl], by rw [hstkE]; rfl, ?_⟩
            apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32LtS; simp only [setAt, beq_self_eq_true, ↓reduceIte]
            refine wp_brIf (fun h => by have h0 : toInt32 0 = 0 := rfl; rw [h0] at h; simp [hblNN, boolToU32] at h) (fun _ => ?_)
            apply wp_localGet; apply wp_localSet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl6]
            apply wp_block
            let piUpInv : StatePred := fun su =>
              su.stack = [] ∧ su.locals 2 = g 10 ∧ su.locals 3 = sp3 ∧
              ∃ j : Nat, j ≤ n ∧ su.locals 7 = UInt32.ofNat j ∧ PiUpInv j (su.locals 11) su.globals su.mem
            refine wp_loop piUpInv (fun su => (su.locals 7).toNat) ?_ ?_
            · exact ⟨rfl, by simp [setAt, hdl2], by simp [setAt, hdl3], n, Nat.le_refl n, by simp [setAt], by simp [setAt, hPU0]⟩
            · intro _ su ⟨⟨hustk, hul2, hul3, j, hjLe, hul7, hPU⟩, humeas⟩
              rcases su with ⟨uloc, ugs, ums, ustks⟩; dsimp only at hustk hul2 hul3 hul7 hPU humeas; cases hustk
              have hjNat : (UInt32.ofNat j).toNat = j := by change j % 2 ^ 32 = j; exact Nat.mod_eq_of_lt (by omega)
              apply wp_localGet; rw [hul7]; apply wp_i32Eqz
              cases j with
              | zero =>
                refine wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32] at h)
                apply wp_localGet
                refine wp_call h66 decode_expr_mk_sort (by rfl) (hPUEnd (uloc 11) ugs ums hPU _ rfl) ?_
                rintro stR ⟨res, hres0, hstkR, B3, S3, hMono3, hresV3, hTyp3⟩; refine ⟨[res], by rw [hstkR]; rfl, ?_⟩
                apply wp_localSet; apply wp_nil; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hul2]
                apply wp_globalSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_ret
                have B3' : ArenaBudget stR.mem (setAt stR.globals 10 (g 10)) l3 e3 dRem :=
                  arenaBudget_of_workStackB_mod B3 rfl (fun k hk => by dsimp [setAt]; rw [beq_false_of_ne hk]; rfl) (fun _ _ => rfl)
                obtain ⟨S3', hMono3'⟩ := completeState_of_workStackB_mod (g' := setAt stR.globals 10 (g 10)) S3 B3 rfl
                  (fun k hk => by dsimp [setAt]; rw [beq_false_of_ne hk]; rfl) (fun _ _ => rfl)
                obtain ⟨hresV3', hresD3'⟩ := hMono3'.1 res hresV3
                exact ⟨Or.inr trivial, res, hres0, rfl, B3', S3', hMono3.trans hMono3', hresV3', by rw [hresD3']; exact hTyp3⟩
              | succ j' =>
                have hjNe : UInt32.ofNat (j' + 1) ≠ 0 := by
                  intro h; have := congrArg UInt32.toNat h; rw [hjNat] at this; have h0 : (0 : UInt32).toNat = 0 := rfl; rw [h0] at this; omega
                refine wp_brIf (fun h => by rw [beq_false_of_ne hjNe] at h; simp [boolToU32] at h) (fun _ => ?_)
                have hjSub : UInt32.ofNat (j' + 1) - 1 = UInt32.ofNat j' := by
                  apply u32_eq_of_toNat; rw [UInt32.toNat_sub, hjNat]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]
                  change (2 ^ 32 - 1 + (j' + 1)) % 2 ^ 32 = j' % 2 ^ 32; omega
                have hj'Nat : (UInt32.ofNat j').toNat = j' := by change j' % 2 ^ 32 = j'; exact Nat.mod_eq_of_lt (by omega)
                have hsp3jNat : (sp3 + (UInt32.ofNat j' <<< (2 : UInt32))).toNat = (g 10).toNat + n * 4 + j' * 4 := by
                  rw [UInt32.toNat_add, hsp3Nat, shl2_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
                obtain ⟨hszU, bodyS1, hdecS1, hTrS1⟩ := hPUStep j' (uloc 11) ugs ums (by omega) hPU
                apply wp_localGet; rw [hul7]; apply wp_i32Const; apply wp_i32Sub; rw [hjSub]; apply wp_localSet
                apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
                simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hul3, h2s]
                apply wp_i32Load0 (by omega); apply wp_localSet
                apply wp_localGet; apply wp_i32Const; simp only [setAt, beq_self_eq_true, ↓reduceIte]
                refine wp_call h30 hdecS1 (by rfl) (hTrS1 _ rfl) ?_
                rintro stS1 ⟨oneLvl, hstkS1, bodyEq, h42, hdecEq, hTrEq⟩; refine ⟨[oneLvl], by rw [hstkS1]; rfl, ?_⟩
                refine wp_call h42 hdecEq (by rfl) (hTrEq _ rfl) ?_
                rintro stEq ⟨isEq, hstkEq, hEqNe0, hEq0⟩; refine ⟨[isEq], by rw [hstkEq]; rfl, ?_⟩
                apply wp_i32Eqz
                by_cases hisEq0 : isEq = 0
                · subst hisEq0; apply wp_ifElse_true (by decide)
                  obtain ⟨bodyIm, h35, hdecIm, hTrIm⟩ := hEq0 rfl
                  apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                  refine wp_call h35 hdecIm (by rfl) (hTrIm _ rfl) ?_
                  rintro stIm ⟨resLvl, hstkIm, hPU'⟩; refine ⟨[resLvl], by rw [hstkIm]; rfl, ?_⟩
                  apply wp_localSet; apply wp_nil; apply wp_br
                  refine ⟨⟨rfl, by simp [setAt, hul2], by simp [setAt, hul3], j', by omega, by simp [setAt], by simp [setAt, hPU']⟩, ?_⟩
                  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hj'Nat]
                  rw [← humeas, hul7, hjNat]; omega
                · apply wp_ifElse_false (by rw [beq_false_of_ne hisEq0]; rfl); apply wp_nil; apply wp_br
                  refine ⟨⟨rfl, by simp [setAt, hul2], by simp [setAt, hul3], j', by omega, by simp [setAt], by simp [setAt, hEqNe0 hisEq0]⟩, ?_⟩
                  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hj'Nat]
                  rw [← humeas, hul7, hjNat]; omega

end Proofs.Completeness
