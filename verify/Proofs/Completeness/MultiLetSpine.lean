import Proofs.Completeness.LetComplete

/-!
  `Proofs.Completeness.MultiLetSpine` — Arbitrary-depth (`n ≥ 1`) `LetE` (`tag = 7`)
  spine witness and loop contracts for `$chk_infer_let` (`spec_243`).
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid

/-- Arbitrary-depth (`n ≥ 1`) `LetE` (`tag = 7`) spine rooted at `nodeAt 0`, with
    `nodeAt (k + 1) = body(nodeAt k)` (field `+16`) for `k < n` and non-`LetE` body `nodeAt n`. -/
structure LetSpine {m g env} (A : ArenaValid m g env []) (n : Nat) (nodeAt : Nat → UInt32) : Prop where
  hn : 1 ≤ n
  hnBound : n < 2 ^ 20
  nodeValid : ∀ k ≤ n, A.exprValid (nodeAt k)
  nodeTag : ∀ k < n, m.read32 (exprAddr (nodeAt k)) = 7
  nodeStep : ∀ k < n, m.read32 (exprAddr (nodeAt k) + 16) = nodeAt (k + 1)
  headNotLet : m.read32 (exprAddr (nodeAt n)) ≠ 7

/-- Up-loop + tail contract for arbitrary-depth (`n ≥ 1`) `$chk_infer_let` (`spec_243`)
    after the first `r2_lctx_restore(tok)`. Handles BOTH early exit when `has_fvar(acc) = 0`
    at any step `j > 0` AND full `j = n .. 0` unfolding via `expr_abstract1` + `expr_instantiate1`. -/
def MultiLetUpContract {m0 g0 env} {m8 : ByteMem} {g8 : Nat → UInt32} {l3 e3 dRem : Nat}
    (S0 : CompleteState m0 g0 env) (e tok bodyTy : UInt32) (n : Nat) (bodyR : FuncBody) : Prop :=
  let sp2 := g0 10 + (UInt32.ofNat n <<< (2 : UInt32))
  ∃ UpInv : Nat → UInt32 → (Nat → UInt32) → ByteMem → Prop,
    UpInv n bodyTy g8 m8 ∧
    (∀ (j : Nat) (acc : UInt32) (gu : Nat → UInt32) (mu : ByteMem),
      j < n → UpInv (j + 1) acc gu mu →
      ∃ Au : ArenaValid mu gu env [], ArenaMono S0.f3.arena Au ∧ Au.exprValid acc ∧
      ((mu.read32 (exprAddr acc + 28) &&& 1) = 0 →
        acc ≠ 0 ∧ ArenaBudget mu gu l3 e3 dRem ∧
        ∃ S2 : CompleteState mu gu env,
          ArenaMono S0.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid acc ∧
          Spec.HasType env [] (S0.f3.arena.denoteExpr e) (S2.f3.arena.denoteExpr acc) ∧
          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tok], gu, mu, []⟩) bodyR.instrs
            (FuncPost (fun st9 => st9.stack = [] ∧ st9.globals = gu ∧ st9.mem = mu))) ∧
      ((mu.read32 (exprAddr acc + 28) &&& 1) ≠ 0 →
        let fvE := mu.read32 (g0 10 + (UInt32.ofNat j <<< (2 : UInt32)))
        let valE := mu.read32 (sp2 + (UInt32.ofNat j <<< (2 : UInt32)))
        Au.exprValid fvE ∧
        let fid' := mu.read32 (exprAddr fvE + 4)
        ∃ bodyAbs : FuncBody, allKernelEnv FuncId.expr_abstract1 = some { numParams := 2, numResults := 1, rawBytes := spec_75.rawBytes } ∧
        Decode.decodeBody spec_75.rawBytes = some bodyAbs ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [acc, fid'], gu, mu, []⟩) bodyAbs.instrs
          (FuncPost (fun stA => ∃ absE : UInt32, stA.stack = [absE] ∧
            ∃ bodyInst1 : FuncBody, allKernelEnv FuncId.expr_instantiate1 = some { numParams := 2, numResults := 1, rawBytes := spec_77.rawBytes } ∧
            Decode.decodeBody spec_77.rawBytes = some bodyInst1 ∧
            WasmTriple allKernelEnv (fun st => st = ⟨initLocals [absE, valE], stA.globals, stA.mem, []⟩) bodyInst1.instrs
              (FuncPost (fun stB => ∃ res : UInt32, stB.stack = [res] ∧
                UpInv j res stB.globals stB.mem)))))) ∧
    (∀ (res : UInt32) (gu : Nat → UInt32) (mu : ByteMem),
      UpInv 0 res gu mu →
      res ≠ 0 ∧ ArenaBudget mu gu l3 e3 dRem ∧
      ∃ S3 : CompleteState mu gu env,
        ArenaMono S0.f3.arena S3.f3.arena ∧ S3.f3.arena.exprValid res ∧
        Spec.HasType env [] (S0.f3.arena.denoteExpr e) (S3.f3.arena.denoteExpr res) ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tok], gu, mu, []⟩) bodyR.instrs
          (FuncPost (fun st9 => st9.stack = [] ∧ st9.globals = gu ∧ st9.mem = mu)))

/-- Down-loop + body + up-loop contract for arbitrary-depth (`n ≥ 1`) `$chk_infer_let` (`spec_243`)
    on `allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
def MultiLetContract {m g env} {l3 e3 dRem : Nat}
    (S : CompleteState m g env) (tok : UInt32) (n : Nat) (nodeAt : Nat → UInt32) : Prop :=
  let sp2 := g 10 + (UInt32.ofNat n <<< (2 : UInt32))
  let gW := setAt g 10 (sp2 + (UInt32.ofNat n <<< (2 : UInt32)))
  ∃ DownInv : Nat → (Nat → UInt32) → ByteMem → Prop,
    DownInv 0 gW m ∧
    (∀ (i : Nat) (gd : Nat → UInt32) (md : ByteMem),
      i < n → DownInv i gd md →
      ∃ Ad : ArenaValid md gd env [], ArenaMono S.f3.arena Ad ∧
      let cur := nodeAt i
      let tyRaw := md.read32 (exprAddr cur + 8)
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tyRaw, g 10, UInt32.ofNat i], gd, md, []⟩)
        body_chk_inst_if_loose.instrs
        (FuncPost (fun stIL1 => ∃ tyInst : UInt32, tyInst ≠ 0 ∧ stIL1.stack = [tyInst] ∧
          ∃ A1 : ArenaValid stIL1.mem stIL1.globals env [], ArenaMono S.f3.arena A1 ∧
          let valRaw := stIL1.mem.read32 (exprAddr cur + 12)
          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [valRaw, g 10, UInt32.ofNat i], stIL1.globals, stIL1.mem, []⟩)
            body_chk_inst_if_loose.instrs
            (FuncPost (fun stIL2 => ∃ valInst : UInt32, valInst ≠ 0 ∧ stIL2.stack = [valInst] ∧
              stIL2.globals 41 = 0 ∧
              WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tyInst], stIL2.globals, stIL2.mem, []⟩) chkInferSortInstrs
                (FuncPost (fun st1 => ∃ uLvl : UInt32, st1.stack = [uLvl] ∧ ¬(toInt32 uLvl < 0) ∧
                  ∃ bodyI : FuncBody, Decode.decodeBody rawBody_infer_type = some bodyI ∧
                  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [valInst], st1.globals, st1.mem, []⟩) bodyI.instrs
                    (FuncPost (fun st2 => ∃ valTy : UInt32, valTy ≠ 0 ∧ st2.stack = [valTy] ∧
                      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [valTy, tyInst], st2.globals, st2.mem, []⟩)
                        body_chk_require_def_eq_types.instrs
                        (FuncPost (fun st3 => ∃ ok : UInt32, ok ≠ 0 ∧ st3.stack = [ok] ∧
                          ∃ A3 : ArenaValid st3.mem st3.globals env [], ArenaMono S.f3.arena A3 ∧
                          let nm := st3.mem.read32 (exprAddr cur + 4)
                          ∃ bodyP : FuncBody, allKernelEnv FuncId.r2_lctx_push = some { numParams := 4, numResults := 1, rawBytes := spec_111.rawBytes } ∧
                          Decode.decodeBody spec_111.rawBytes = some bodyP ∧
                          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [nm, tyInst, valInst, 0], st3.globals, st3.mem, []⟩) bodyP.instrs
                            (FuncPost (fun st4 => ∃ fid : UInt32, fid ≠ 0 ∧ st4.stack = [fid] ∧
                              ∃ bodyFv : FuncBody, allKernelEnv FuncId.expr_mk_fvar = some { numParams := 1, numResults := 1, rawBytes := spec_65.rawBytes } ∧
                              Decode.decodeBody spec_65.rawBytes = some bodyFv ∧
                              WasmTriple allKernelEnv (fun st => st = ⟨initLocals [fid], st4.globals, st4.mem, []⟩) bodyFv.instrs
                                (FuncPost (fun st5 => ∃ fvE : UInt32, st5.stack = [fvE] ∧
                                  Kernel.memSizeBytes ≤ st5.mem.sizeBytes ∧
                                  st5.mem.read32 (exprAddr cur + 16) = nodeAt (i + 1) ∧
                                  ∀ (mW : ByteMem), mW.sizeBytes = st5.mem.sizeBytes →
                                    mW.read32 (g 10 + (UInt32.ofNat i <<< (2 : UInt32))) = fvE →
                                    mW.read32 (sp2 + (UInt32.ofNat i <<< (2 : UInt32))) = valInst →
                                    DownInv (i + 1) st5.globals mW))))))))))))))) ∧
    (∀ (gd : Nat → UInt32) (md : ByteMem), DownInv n gd md →
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [nodeAt n, g 10, UInt32.ofNat n], gd, md, []⟩)
        body_chk_inst_if_loose.instrs
        (FuncPost (fun st6 => ∃ bodyInst : UInt32, bodyInst ≠ 0 ∧ st6.stack = [bodyInst] ∧
          ∃ bodyI : FuncBody, Decode.decodeBody rawBody_infer_type = some bodyI ∧
          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [bodyInst], st6.globals, st6.mem, []⟩) bodyI.instrs
            (FuncPost (fun st7 => ∃ bodyTy : UInt32, bodyTy ≠ 0 ∧ st7.stack = [bodyTy] ∧
              ∃ bodyR : FuncBody, allKernelEnv FuncId.r2_lctx_restore = some { numParams := 1, numResults := 0, rawBytes := spec_116.rawBytes } ∧
              Decode.decodeBody spec_116.rawBytes = some bodyR ∧
              WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tok], setAt st7.globals 6 0, st7.mem, []⟩) bodyR.instrs
                (FuncPost (fun st8 => st8.stack = [] ∧
                  MultiLetUpContract (l3 := l3) (e3 := e3) (dRem := dRem) (m8 := st8.mem) (g8 := st8.globals) S (nodeAt 0) tok bodyTy n bodyR)))))))

end Proofs.Completeness
