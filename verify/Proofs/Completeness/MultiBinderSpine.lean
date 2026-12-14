import Proofs.Completeness.BinderComplete

/-!
  `Proofs.Completeness.MultiBinderSpine` — Arbitrary-depth (`n ≥ 1`) Binder Spine
  witness and loop contracts for `$chk_infer_binder` (`spec_240`) covering BOTH
  `Lam` (`isForall = 0`, `tag = 5`) and `ForallE` (`isForall = 1`, `tag = 6`).
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.InferAppBinder

/-- Arbitrary-depth (`n ≥ 1`) homogeneous `Lam` (`isForall = 0`, `tag = 5`) or
    `ForallE` (`isForall = 1`, `tag = 6`) spine rooted at `nodeAt 0`, with
    `nodeAt (k + 1) = body(nodeAt k)` for `k < n` and non-matching body `nodeAt n`. -/
structure BinderSpine {m g env} (A : ArenaValid m g env []) (isForall : UInt32)
    (n : Nat) (nodeAt : Nat → UInt32) : Prop where
  hn : 1 ≤ n
  hnBound : n < 2 ^ 20
  nodeValid : ∀ k ≤ n, A.exprValid (nodeAt k)
  nodeTag : ∀ k < n, m.read32 (exprAddr (nodeAt k)) = if isForall = 1 then 6 else 5
  nodeStep : ∀ k < n, m.read32 (exprAddr (nodeAt k) + 12) = nodeAt (k + 1)
  headNotSame : m.read32 (exprAddr (nodeAt n)) ≠ if isForall = 1 then 6 else 5

/-- Up-loop contract for arbitrary-depth (`n ≥ 1`) `$chk_infer_binder` (`spec_240`)
    after `r2_lctx_restore(tok)`. -/
def MultiBinderUpContract {m0 g0 env} {m8 : ByteMem} {g8 : Nat → UInt32} {l3 e3 dRem : Nat}
    (S0 : CompleteState m0 g0 env) (e isForall bodyTy : UInt32) (n : Nat) : Prop :=
  if isForall = 1 then
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [bodyTy], g8, m8, []⟩) VerticalF2.ensureSortInstrs
      (FuncPost (fun stE => ∃ bodyLvl : UInt32, stE.stack = [bodyLvl] ∧ ¬(toInt32 bodyLvl < 0) ∧
        ∃ PiUpInv : Nat → UInt32 → (Nat → UInt32) → ByteMem → Prop,
          PiUpInv n bodyLvl stE.globals stE.mem ∧
          (∀ (i : Nat) (accLvl : UInt32) (gu : Nat → UInt32) (mu : ByteMem),
            i < n → PiUpInv (i + 1) accLvl gu mu →
            Kernel.memSizeBytes ≤ mu.sizeBytes ∧
            let domLvl := mu.read32 (g0 10 + (UInt32.ofNat n <<< (2 : UInt32)) + (UInt32.ofNat i <<< (2 : UInt32)))
            ∃ bodyS1 : FuncBody, Decode.decodeBody rawBody_level_mk_succ = some bodyS1 ∧
            WasmTriple allKernelEnv (fun st => st = ⟨initLocals [0], gu, mu, []⟩) bodyS1.instrs
              (FuncPost (fun stS1 => ∃ oneLvl : UInt32, stS1.stack = [oneLvl] ∧
                ∃ bodyEq : FuncBody, allKernelEnv FuncId.level_is_equiv = some { numParams := 2, numResults := 1, rawBytes := spec_42.rawBytes } ∧
                Decode.decodeBody spec_42.rawBytes = some bodyEq ∧
                WasmTriple allKernelEnv (fun st => st = ⟨initLocals [domLvl, oneLvl], stS1.globals, stS1.mem, []⟩) bodyEq.instrs
                  (FuncPost (fun stEq => ∃ isEq : UInt32, stEq.stack = [isEq] ∧
                    (isEq ≠ 0 → PiUpInv i accLvl stEq.globals stEq.mem) ∧
                    (isEq = 0 →
                      ∃ bodyIm : FuncBody, allKernelEnv FuncId.level_mk_imax = some { numParams := 2, numResults := 1, rawBytes := spec_35.rawBytes } ∧
                      Decode.decodeBody spec_35.rawBytes = some bodyIm ∧
                      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [domLvl, accLvl], stEq.globals, stEq.mem, []⟩) bodyIm.instrs
                        (FuncPost (fun stIm => ∃ resLvl : UInt32, stIm.stack = [resLvl] ∧
                          PiUpInv i resLvl stIm.globals stIm.mem)))))))) ∧
          (∀ (accLvl : UInt32) (gu : Nat → UInt32) (mu : ByteMem),
            PiUpInv 0 accLvl gu mu →
            WasmTriple allKernelEnv (fun st => st = ⟨initLocals [accLvl], gu, mu, []⟩) exprMkSortInstrs
              (FuncPost (fun stR => ∃ res : UInt32, res ≠ 0 ∧ stR.stack = [res] ∧
                ArenaBudget stR.mem stR.globals l3 e3 dRem ∧
                ∃ S3 : CompleteState stR.mem stR.globals env,
                  ArenaMono S0.f3.arena S3.f3.arena ∧ S3.f3.arena.exprValid res ∧
                  Spec.HasType env [] (S0.f3.arena.denoteExpr e) (S3.f3.arena.denoteExpr res))))))
  else
    ∃ bodyAbs : FuncBody, allKernelEnv FuncId.r2_abstract_range = some { numParams := 3, numResults := 1, rawBytes := spec_136.rawBytes } ∧
    Decode.decodeBody spec_136.rawBytes = some bodyAbs ∧
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [bodyTy, 0, UInt32.ofNat n], g8, m8, []⟩) bodyAbs.instrs
      (FuncPost (fun stAbs => ∃ absTy : UInt32, stAbs.stack = [absTy] ∧
        ∃ LamUpInv : Nat → UInt32 → (Nat → UInt32) → ByteMem → Prop,
          LamUpInv n absTy stAbs.globals stAbs.mem ∧
          (∀ (i : Nat) (acc : UInt32) (gu : Nat → UInt32) (mu : ByteMem),
            i < n → LamUpInv (i + 1) acc gu mu →
            ∃ Au : ArenaValid mu gu env [], ArenaMono S0.f3.arena Au ∧
            let nd := mu.read32 (g0 10 + (UInt32.ofNat n <<< (2 : UInt32)) + (UInt32.ofNat i <<< (2 : UInt32)))
            Au.exprValid nd ∧
            let nm := mu.read32 (exprAddr nd + 4)
            let domE := mu.read32 (exprAddr nd + 8)
            let bi := mu.read32 (exprAddr nd + 16)
            ∃ bodyMk : FuncBody, allKernelEnv FuncId.expr_mk_forall = some { numParams := 4, numResults := 1, rawBytes := spec_73.rawBytes } ∧
            Decode.decodeBody spec_73.rawBytes = some bodyMk ∧
            WasmTriple allKernelEnv (fun st => st = ⟨initLocals [nm, domE, acc, bi], gu, mu, []⟩) bodyMk.instrs
              (FuncPost (fun stR => ∃ acc' : UInt32, stR.stack = [acc'] ∧
                LamUpInv i acc' stR.globals stR.mem))) ∧
          (∀ (res : UInt32) (gu : Nat → UInt32) (mu : ByteMem),
            LamUpInv 0 res gu mu →
            res ≠ 0 ∧ ArenaBudget mu gu l3 e3 dRem ∧
            ∃ S3 : CompleteState mu gu env,
              ArenaMono S0.f3.arena S3.f3.arena ∧ S3.f3.arena.exprValid res ∧
              Spec.HasType env [] (S0.f3.arena.denoteExpr e) (S3.f3.arena.denoteExpr res))))

/-- Down-loop + body + up-loop contract for arbitrary-depth (`n ≥ 1`) `$chk_infer_binder` (`spec_240`)
    on `allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
def MultiBinderContract {m g env} {l3 e3 dRem : Nat}
    (S : CompleteState m g env) (isForall tok : UInt32) (n : Nat) (nodeAt : Nat → UInt32) : Prop :=
  let sp3 := g 10 + (UInt32.ofNat n <<< (2 : UInt32))
  let gW := setAt g 10 (sp3 + (UInt32.ofNat n <<< (2 : UInt32)))
  ∃ DownInv : Nat → (Nat → UInt32) → ByteMem → Prop,
    DownInv 0 gW m ∧
    (∀ (i : Nat) (gd : Nat → UInt32) (md : ByteMem),
      i < n → DownInv i gd md →
      ∃ Ad : ArenaValid md gd env [], ArenaMono S.f3.arena Ad ∧
      let cur := nodeAt i
      let domRaw := md.read32 (exprAddr cur + 8)
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [domRaw, g 10, UInt32.ofNat i], gd, md, []⟩)
        body_chk_inst_if_loose.instrs
        (FuncPost (fun stIL => ∃ domInst : UInt32, domInst ≠ 0 ∧ stIL.stack = [domInst] ∧
          Kernel.memSizeBytes ≤ stIL.mem.sizeBytes ∧
          (isForall = 0 → stIL.globals 41 = 0) ∧
          (∀ (mD : ByteMem), mD.sizeBytes = stIL.mem.sizeBytes →
            (∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → mD.read8 x = stIL.mem.read8 x) →
            (isForall = 0 → mD.read32 (sp3 + (UInt32.ofNat i <<< (2 : UInt32))) = cur) →
            WasmTriple allKernelEnv (fun st => st = ⟨initLocals [domInst], stIL.globals, mD, []⟩) VerticalF2.chkInferSortInstrs
              (FuncPost (fun st1 => ∃ domLvl : UInt32, st1.stack = [domLvl] ∧ ¬(toInt32 domLvl < 0) ∧
                ∃ A1 : ArenaValid st1.mem st1.globals env [], ArenaMono S.f3.arena A1 ∧
                (∀ (mS : ByteMem), mS.sizeBytes = st1.mem.sizeBytes →
                  (∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → mS.read8 x = st1.mem.read8 x) →
                  (isForall = 1 → mS.read32 (sp3 + (UInt32.ofNat i <<< (2 : UInt32))) = domLvl) →
                  let nm := mS.read32 (exprAddr cur + 4)
                  let bi := mS.read32 (exprAddr cur + 16)
                  ∃ bodyP : FuncBody, allKernelEnv FuncId.r2_lctx_push = some { numParams := 4, numResults := 1, rawBytes := spec_111.rawBytes } ∧
                  Decode.decodeBody spec_111.rawBytes = some bodyP ∧
                  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [nm, domInst, 0, bi], st1.globals, mS, []⟩) bodyP.instrs
                    (FuncPost (fun st2 => ∃ fid : UInt32, fid ≠ 0 ∧ st2.stack = [fid] ∧
                      ∃ bodyFv : FuncBody, allKernelEnv FuncId.expr_mk_fvar = some { numParams := 1, numResults := 1, rawBytes := spec_65.rawBytes } ∧
                      Decode.decodeBody spec_65.rawBytes = some bodyFv ∧
                      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [fid], st2.globals, st2.mem, []⟩) bodyFv.instrs
                        (FuncPost (fun st3 => ∃ fvE : UInt32, st3.stack = [fvE] ∧
                          Kernel.memSizeBytes ≤ st3.mem.sizeBytes ∧
                          st3.mem.read32 (exprAddr cur + 12) = nodeAt (i + 1) ∧
                          ∀ (mW : ByteMem), mW.sizeBytes = st3.mem.sizeBytes →
                            mW.read32 (g 10 + (UInt32.ofNat i <<< (2 : UInt32))) = fvE →
                            DownInv (i + 1) st3.globals mW))))))))))) ∧
    (∀ (gd : Nat → UInt32) (md : ByteMem), DownInv n gd md →
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [nodeAt n, g 10, UInt32.ofNat n], gd, md, []⟩)
        body_chk_inst_if_loose.instrs
        (FuncPost (fun st4 => ∃ bodyInst : UInt32, bodyInst ≠ 0 ∧ st4.stack = [bodyInst] ∧
          ∃ bodyI : FuncBody, Decode.decodeBody rawBody_infer_type = some bodyI ∧
          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [bodyInst], st4.globals, st4.mem, []⟩) bodyI.instrs
            (FuncPost (fun st5 => ∃ bodyTy : UInt32, bodyTy ≠ 0 ∧ st5.stack = [bodyTy] ∧
              ∃ bodyR : FuncBody, allKernelEnv FuncId.r2_lctx_restore = some { numParams := 1, numResults := 0, rawBytes := spec_116.rawBytes } ∧
              Decode.decodeBody spec_116.rawBytes = some bodyR ∧
              WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tok], setAt st5.globals 6 0, st5.mem, []⟩) bodyR.instrs
                (FuncPost (fun st6 => st6.stack = [] ∧
                  MultiBinderUpContract (l3 := l3) (e3 := e3) (dRem := dRem) (m8 := st6.mem) (g8 := st6.globals) S (nodeAt 0) isForall bodyTy n)))))))

/-- Helper WP for the post-sort `r2_lctx_push` + `expr_mk_fvar` + Work Stack B store step
    in the down-loop of `$chk_infer_binder` (`spec_240`). -/
theorem binder_after_sort_wp {m g env} {n i : Nat} {isForall tok domInst sp3 : UInt32}
    {nodeAt : Nat → UInt32} (S : CompleteState m g env) (hsp : BinderSpine S.f3.arena isForall n nodeAt)
    (hltI : i < n) (hSpLo : 0x3B000000 ≤ (g 10).toNat) (hSpHi : (g 10).toNat + n * 8 ≤ 1006632944)
    {DownInv : Nat → (Nat → UInt32) → ByteMem → Prop}
    {mS : ByteMem} {gS : Nat → UInt32} (AS : ArenaValid mS gS env []) (hMonoS : ArenaMono S.f3.arena AS)
    (hPush : ∃ bodyP : FuncBody, allKernelEnv FuncId.r2_lctx_push = some { numParams := 4, numResults := 1, rawBytes := spec_111.rawBytes } ∧
      Decode.decodeBody spec_111.rawBytes = some bodyP ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [mS.read32 (exprAddr (nodeAt i) + 4), domInst, 0, mS.read32 (exprAddr (nodeAt i) + 16)], gS, mS, []⟩) bodyP.instrs
        (FuncPost (fun st2 => ∃ fid : UInt32, fid ≠ 0 ∧ st2.stack = [fid] ∧
          ∃ bodyFv : FuncBody, allKernelEnv FuncId.expr_mk_fvar = some { numParams := 1, numResults := 1, rawBytes := spec_65.rawBytes } ∧
          Decode.decodeBody spec_65.rawBytes = some bodyFv ∧
          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [fid], st2.globals, st2.mem, []⟩) bodyFv.instrs
            (FuncPost (fun st3 => ∃ fvE : UInt32, st3.stack = [fvE] ∧
              Kernel.memSizeBytes ≤ st3.mem.sizeBytes ∧
              st3.mem.read32 (exprAddr (nodeAt i) + 12) = nodeAt (i + 1) ∧
              ∀ (mW : ByteMem), mW.sizeBytes = st3.mem.sizeBytes →
                mW.read32 (g 10 + (UInt32.ofNat i <<< (2 : UInt32))) = fvE →
                DownInv (i + 1) st3.globals mW)))))
    {locS : Nat → UInt32}
    (hs1 : locS 1 = isForall) (hs2 : locS 2 = g 10) (hs3 : locS 3 = sp3) (hs4 : locS 4 = g 6)
    (hs5 : locS 5 = nodeAt i) (hs6 : locS 6 = UInt32.ofNat n) (hs7 : locS 7 = UInt32.ofNat i)
    (hs9 : locS 9 = domInst) (hs15 : locS 15 = tok) :
    WasmWP allKernelEnv
      [.localGet 5, .call FuncId.chk_expr_a, .localGet 9, .i32Const 0, .localGet 5, .call FuncId.chk_expr_d,
       .call FuncId.r2_lctx_push, .localSet 12, .localGet 12, .i32Eqz, .brIf 2,
       .localGet 2, .localGet 7, .i32Const 2, .i32Shl, .i32Add, .localGet 12, .call FuncId.expr_mk_fvar, .i32Store 2 0,
       .localGet 5, .call FuncId.chk_expr_c, .localSet 5, .localGet 7, .i32Const 1, .i32Add, .localSet 7, .br 0]
      ⟨locS, gS, mS, []⟩
      (fun c s' => match c with
        | .br 0 =>
          (s'.stack = [] ∧ s'.locals 1 = isForall ∧ s'.locals 2 = g 10 ∧ s'.locals 3 = sp3 ∧
           s'.locals 4 = g 6 ∧ s'.locals 6 = UInt32.ofNat n ∧ s'.locals 15 = tok ∧
           s'.locals 5 = nodeAt (i + 1) ∧ s'.locals 7 = UInt32.ofNat (i + 1) ∧ DownInv (i + 1) s'.globals s'.mem) ∧
          n - (s'.locals 7).toNat < n - i
        | _ => False) := by
  have h207 : allKernelEnv FuncId.chk_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a } := subVertical_allKernelEnv.get (by decide) rfl
  have h209 : allKernelEnv FuncId.chk_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_c } := subVertical_allKernelEnv.get (by decide) rfl
  have h210 : allKernelEnv FuncId.chk_expr_d = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_d } := subVertical_allKernelEnv.get (by decide) rfl
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hmax : exprMaxEntries = 20971519 := rfl
  have h2s : (2 : UInt32) &&& 31 = 2 := by decide
  have hnB := hsp.hnBound
  have hiLe : i ≤ n := Nat.le_of_lt hltI
  have hiNat : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
  have hip1 : UInt32.ofNat i + 1 = UInt32.ofNat (i + 1) := by
    apply u32_eq_of_toNat; rw [UInt32.toNat_add, hiNat]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; rfl
  have hip1Nat : (UInt32.ofNat (i + 1)).toNat = i + 1 := by change (i + 1) % 2 ^ 32 = i + 1; exact Nat.mod_eq_of_lt (by omega)
  have hiShl : (UInt32.ofNat i <<< (2 : UInt32)).toNat = i * 4 := by
    rw [UInt32.toNat_shiftLeft, hiNat]; have h2 : (2 : UInt32).toNat % 32 = 2 := (by decide); rw [h2, Nat.shiftLeft_eq]; omega
  have hsp2iNat : (g 10 + (UInt32.ofNat i <<< (2 : UInt32))).toNat = (g 10).toNat + i * 4 := by
    rw [UInt32.toNat_add, hiShl, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨bodyP, h111, hdecP, hTrP⟩ := hPush
  have hcurVS := (hMonoS.1 (nodeAt i) (hsp.nodeValid i hiLe)).1
  apply wp_localGet; rw [hs5]
  refine wp_call h207 decode_chk_expr_a (by rfl) (chk_expr_field_triple' AS hcurVS 4 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro stA ⟨hstkA, hgA, hmA⟩; rw [hgA, hmA]; refine ⟨[mS.read32 (exprAddr (nodeAt i) + 4)], by rw [hstkA]; rfl, ?_⟩
  apply wp_localGet; rw [hs9]; apply wp_i32Const; apply wp_localGet; rw [hs5]
  refine wp_call h210 decode_chk_expr_d (by rfl) (chk_expr_field_triple' AS hcurVS 16 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro stD ⟨hstkD, hgD, hmD⟩; rw [hgD, hmD]; refine ⟨[mS.read32 (exprAddr (nodeAt i) + 16)], by rw [hstkD]; rfl, ?_⟩
  refine wp_call h111 hdecP (by rfl) (hTrP _ rfl) ?_
  rintro st2 ⟨fid, hfid0, hstk2, bodyFv, h65, hdecFv, hTrFv⟩; refine ⟨[fid], by rw [hstk2]; rfl, ?_⟩
  apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  refine wp_brIf (fun h => by rw [beq_false_of_ne hfid0] at h; simp [boolToU32] at h) (fun _ => ?_)
  apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localGet
  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hs2, hs7, h2s]
  refine wp_call h65 hdecFv (by rfl) (hTrFv _ rfl) ?_
  rintro st3 ⟨fvE, hstk3, hsz3, hbody3, hAfterW⟩; refine ⟨[fvE], by rw [hstk3]; rfl, ?_⟩
  apply wp_i32Store0 (by omega); intro mW hmW; have hszW := ByteMem.store32_sizeBytes hmW
  have hfvW : mW.read32 (g 10 + (UInt32.ofNat i <<< (2 : UInt32))) = fvE := read32_store32_self' hmW (by omega)
  have hcurLt := S.f3.arena.expr_valid_lt (nodeAt i) (hsp.nodeValid i hiLe)
  have hcea := exprAddr_toNat (nodeAt i) hcurLt
  have hbodyW : mW.read32 (exprAddr (nodeAt i) + 12) = nodeAt (i + 1) := by
    have h12 : (exprAddr (nodeAt i) + 12).toNat = 0x06800000 + (nodeAt i).toNat * 32 + 12 := by
      rw [UInt32.toNat_add, hcea]; have : (12 : UInt32).toNat = 12 := rfl; omega
    have hdisj : ∀ b : UInt32, b.toNat < 4 → mW.read8 (exprAddr (nodeAt i) + 12 + b) = st3.mem.read8 (exprAddr (nodeAt i) + 12 + b) := fun b hb =>
      ByteMem.read8_store32_disjoint hmW (by omega) (Or.inl (by rw [UInt32.toNat_add, h12, Nat.mod_eq_of_lt (by omega)]; omega))
    have hEq : mW.read32 (exprAddr (nodeAt i) + 12) = st3.mem.read32 (exprAddr (nodeAt i) + 12) := by
      unfold ByteMem.read32; have h0 := hdisj 0 (by decide); simp only [UInt32.add_zero] at h0
      rw [h0, hdisj 1 (by decide), hdisj 2 (by decide), hdisj 3 (by decide)]
    rw [hEq, hbody3]
  have hTrC : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [nodeAt i], st3.globals, mW, []⟩)
      (exprFieldInstrs 0x0680000C)
      (FuncPost (fun st' => st'.stack = [nodeAt (i + 1)] ∧ st'.globals = st3.globals ∧ st'.mem = mW)) := by
    rintro _ rfl; unfold exprFieldInstrs FuncPost; apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
    simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
    have h5s : (5 : UInt32) &&& 31 = 5 := by decide
    have hEqC : (0x0680000C : UInt32) + nodeAt i <<< (5 &&& 31) = exprAddr (nodeAt i) + 12 := by
      rw [h5s]; apply u32_eq_of_toNat
      have hsh : (nodeAt i <<< 5).toNat = (nodeAt i).toNat * 32 := by
        rw [UInt32.toNat_shiftLeft]; have : (5 : UInt32).toNat % 32 = 5 := by decide
        rw [this, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
      rw [UInt32.toNat_add, UInt32.toNat_add, hsh, hcea]
      have h12n : (12 : UInt32).toNat = 12 := rfl; have hb : (0x0680000C : UInt32).toNat = 0x0680000C := rfl
      rw [h12n, hb, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hEqC]; have h12n : (12 : UInt32).toNat = 12 := rfl
    apply wp_i32Load0 (by rw [UInt32.toNat_add, hcea, h12n, Nat.mod_eq_of_lt (by omega), hszW]; omega); apply wp_nil
    exact ⟨Or.inl rfl, by rw [hbodyW], rfl, rfl⟩
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hs5]
  refine wp_call h209 decode_chk_expr_c (by rfl) (hTrC _ rfl) ?_
  rintro stC ⟨hstkC, hgC, hmC⟩; rw [hgC, hmC]; refine ⟨[nodeAt (i + 1)], by rw [hstkC]; rfl, ?_⟩
  apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet; apply wp_br
  refine ⟨⟨rfl, by simp [setAt, hs1], by simp [setAt, hs2], by simp [setAt, hs3], by simp [setAt, hs4],
    by simp [setAt, hs6], by simp [setAt, hs15], by simp [setAt],
    by simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hs7, hip1], hAfterW mW hszW hfvW⟩, ?_⟩
  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hs7, hip1, hip1Nat]; omega

end Proofs.Completeness
