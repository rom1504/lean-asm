import Proofs.NdjsonEntry.WasiStartExec
import Proofs.InitValid

/-!
  `Proofs.NdjsonEntry.WasiStartContracts` — Wave 28 Track A4:
  Callee contracts (`WasiStartContracts`) and host-safety summary
  (`verify_wasi_start_host_sound`) for the decoded 591-byte WASI Preview 1
  `_start` (`GeneratedVerify.spec_362`).
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.TypedDecode Kernel Spec Generated.Vertical GeneratedVerify
open Proofs.VerticalCore Proofs.VerticalF3

/-- Callee contracts for the WASI `_start` entry point (`GeneratedVerify.spec_362`). -/
structure WasiStartContracts (host : WasiHost) (tenv : TypedModuleEnv) : Prop where
  kernelInit_ok : ∀ m0 g0,
    m0.sizeBytes = Kernel.memSizeBytes →
    (∀ a : UInt32, ¬ WasiScratchRegion a.toNat → m0.read8 a = 0) →
    g0 = Proofs.InitValid.initGlobals →
    ∃ spec body, tenv.funcs FuncId.kernel_init = some spec ∧
      spec.sig = { paramTypes := [], resultTypes := [] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host tenv body.instrs
        { locals := initTypedLocals [] body.localTypes, globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧ st'.stack = [] ∧
          ∃ g', st'.globals = liftLocals g' ∧ WasiArenaInv st'.mem g' [])
        (fun code _ => code ≠ 0)
  streamInit_ok : ∀ m0 g0 env0, WasiArenaInv m0 g0 env0 →
    ∃ spec body, tenv.funcs FuncId.ndj_stream_init = some spec ∧
      spec.sig = { paramTypes := [], resultTypes := [] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host tenv body.instrs
        { locals := initTypedLocals [] body.localTypes, globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧ st'.stack = [] ∧
          ∃ g', st'.globals = liftLocals g' ∧ WasiArenaInv st'.mem g' env0)
        (fun code _ => code ≠ 0)
  processLine_ok : ∀ linePtr lineLen m0 g0 env0, WasiArenaInv m0 g0 env0 →
    ∃ spec body, tenv.funcs FuncId.ndj_process_line = some spec ∧
      spec.sig = { paramTypes := [.i32, .i32], resultTypes := [.i32] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host tenv body.instrs
        { locals := initTypedLocals [.i32 linePtr, .i32 lineLen] body.localTypes,
          globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧
          (st'.stack = [.i32 0] ∨ st'.stack = [.i32 1]) ∧
          ∃ g' ext, st'.globals = liftLocals g' ∧ WasiArenaInv st'.mem g' (ext ++ env0))
        (fun code _ => code ≠ 0)
  wasiFail_exits_nonzero : ∀ code m0 g0,
    ∃ spec body, tenv.funcs VerifyFuncId.wasi_fail = some spec ∧
      spec.sig = { paramTypes := [.i32], resultTypes := [] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host tenv body.instrs
        { locals := initTypedLocals [.i32 code] body.localTypes,
          globals := liftLocals g0, mem := m0, stack := [] }
        (fun _ _ => False)
        (fun exitCode _ => exitCode ≠ 0)
  checkCanaries_ok : ∀ m0 g0 env0, WasiArenaInv m0 g0 env0 →
    ∃ spec body, tenv.funcs FuncId.check_canaries = some spec ∧
      spec.sig = { paramTypes := [], resultTypes := [.i32] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host tenv body.instrs
        { locals := initTypedLocals [] body.localTypes, globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧
          (∃ v : UInt32, st'.stack = [.i32 v]) ∧
          st'.globals = liftLocals g0 ∧ st'.mem = m0)
        (fun code _ => code ≠ 0)
  declsChecked_ok : ∀ m0 g0,
    ∃ spec body, tenv.funcs FuncId.get_ndjson_decls_checked = some spec ∧
      spec.sig = { paramTypes := [], resultTypes := [.i32] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host tenv body.instrs
        { locals := initTypedLocals [] body.localTypes, globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧
          (∃ v : UInt32, st'.stack = [.i32 v]) ∧
          st'.globals = liftLocals g0 ∧ st'.mem = m0)
        (fun code _ => code ≠ 0)
  fmtU32_ok : ∀ val dst m0 g0 env0, WasiArenaInv m0 g0 env0 →
    0x00000120 ≤ dst.toNat → dst.toNat + 16 ≤ 0x00000180 →
    ∃ spec body, tenv.funcs VerifyFuncId.wasi_fmt_u32 = some spec ∧
      spec.sig = { paramTypes := [.i32, .i32], resultTypes := [.i32] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host tenv body.instrs
        { locals := initTypedLocals [.i32 val, .i32 dst] body.localTypes,
          globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧
          (∃ len : UInt32, st'.stack = [.i32 len] ∧ len.toNat ≤ 10) ∧
          st'.globals = liftLocals g0 ∧ WasiArenaInv st'.mem g0 env0)
        (fun code _ => code ≠ 0)
  writeAll_ok : ∀ fd ptr len m0 g0 env0, WasiArenaInv m0 g0 env0 →
    ∃ spec body, tenv.funcs VerifyFuncId.wasi_write_all = some spec ∧
      spec.sig = { paramTypes := [.i32, .i32, .i32], resultTypes := [] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host tenv body.instrs
        { locals := initTypedLocals [.i32 fd, .i32 ptr, .i32 len] body.localTypes,
          globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧ st'.stack = [] ∧
          st'.globals = liftLocals g0 ∧ WasiArenaInv st'.mem g0 env0)
        (fun code _ => code ≠ 0)
  setError_ok : ∀ code a b m0 g0,
    ∃ spec body, tenv.funcs FuncId.set_error = some spec ∧
      spec.sig = { paramTypes := [.i32, .i32, .i32], resultTypes := [] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host tenv body.instrs
        { locals := initTypedLocals [.i32 code, .i32 a, .i32 b] body.localTypes,
          globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧ st'.stack = [] ∧
          st'.globals = liftLocals g0)
        (fun code _ => code ≠ 0)
  getError_ok : ∀ m0 g0,
    ∃ spec body, tenv.funcs FuncId.get_error = some spec ∧
      spec.sig = { paramTypes := [], resultTypes := [.i32] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host tenv body.instrs
        { locals := initTypedLocals [] body.localTypes, globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧
          (∃ v : UInt32, st'.stack = [.i32 v]) ∧
          st'.globals = liftLocals g0 ∧ st'.mem = m0)
        (fun code _ => code ≠ 0)

/-- **WASI `_start` Real-Bytecode Decode + Host Safety Summary Theorem**:
    Certifies exact zero-axiom decode of 591-byte `GeneratedVerify.spec_362` and
    `WasiArenaInv` preservation for all WASI host imports + `memory.copy` tail-shift. -/
theorem verify_wasi_start_host_sound (host : WasiHost) (hHost : WasiHostSound host) :
    TypedDecode.decodeTypedBody GeneratedVerify.spec_362.rawBytes =
      some ⟨wasiStartLocalTypes, verifyWasiStartTInstrs⟩ ∧
    (∀ cid prec outPtr m0 m1 errno g env,
      (outPtr = 0x00000180 ∨ outPtr = 0x00000188) →
      host.clockTimeGet cid prec outPtr m0 = some (errno, m1) →
      WasiArenaInv m0 g env → WasiArenaInv m1 g env) ∧
    (∀ m0 m1 errno validLen chunk g env,
      m0.read32 0x00000100 = 0x42000000 + validLen →
      m0.read32 0x00000104 = chunk →
      validLen.toNat + chunk.toNat ≤ 0x01FFFFF0 →
      host.fdRead 0 0x00000100 1 0x00000108 m0 = some (errno, m1) →
      WasiArenaInv m0 g env → WasiArenaInv m1 g env) ∧
    (∀ m0 m1 src len g env,
      len.toNat ≤ 0x01FFFFF0 →
      m0.copyBytes 0x42000000 src len = some m1 →
      WasiArenaInv m0 g env → WasiArenaInv m1 g env) :=
  ⟨decode_verify_wasi_start,
   fun _ _ _ _ _ _ _ _ hOut hC hI => wasi_clock_preserves_inv hHost hOut hC hI,
   fun _ _ _ _ _ _ _ hP hL hC hR hI => wasi_fd_read_preserves_inv hHost hP hL hC hR hI,
   fun _ _ _ _ _ _ hL hC hI => wasi_tail_copy_preserves_inv hL hC hI⟩

end Proofs.NdjsonEntry
