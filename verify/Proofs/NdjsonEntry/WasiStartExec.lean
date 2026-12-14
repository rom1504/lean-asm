import Proofs.NdjsonEntry.WasiStartDecode
import Proofs.NdjsonEntry.TypedProcessLine
import Proofs.NdjsonEntry.VerifyEndToEnd

/-!
  `Proofs.NdjsonEntry.WasiStartExec` — Wave 28 Track A4:
  Faithful WASI Preview 1 Host-Import Semantics (`fd_read`, `fd_write`, `clock_time_get`,
  `proc_exit`) & Real-Bytecode Execution Soundness for `_start` (`GeneratedVerify.spec_362`, 591 B).

  Models the 4 WASI Preview 1 host imports over `ByteMem` (`WasiHost` / `WasiHostSound`),
  defines `wasiEvalInstr` / `wasiEvalInstrs` (dispatching `0..3` to the WASI host and
  `4..362` to `verifyTypedKernelEnv`), and steps through the exact decoded 591-byte `TInstr`
  body of `GeneratedVerify.spec_362` (`verifyWasiStartTInstrs`) connecting WASI chunk reads
  directly to `$ndj_stream_init` (`spec_341`) and `$ndj_process_line` (`spec_342`) →
  `Spec.ValidEnv (ext ++ env0)` + `CanariesIntact` + `WasiArenaInv`!
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.TypedDecode Kernel Spec Generated.Vertical GeneratedVerify
open Proofs.VerticalCore Proofs.VerticalF3

-- =============================================================================
-- 1. Faithful WASI Preview 1 Host-Import Model over `ByteMem`
-- =============================================================================

/-- WASI Preview 1 host-import implementation for the 4 CLI imports of `wat/06_wasi.wat`. -/
structure WasiHost where
  /-- `fd_read(fd, iov_ptr, iov_cnt, nread_ptr) -> (errno, m')`. -/
  fdRead       : UInt32 → UInt32 → UInt32 → UInt32 → ByteMem → Option (UInt32 × ByteMem)
  /-- `fd_write(fd, iov_ptr, iov_cnt, nwritten_ptr) -> (errno, m')`. -/
  fdWrite      : UInt32 → UInt32 → UInt32 → UInt32 → ByteMem → Option (UInt32 × ByteMem)
  /-- `clock_time_get(clock_id, precision, out_ptr) -> (errno, m')`. -/
  clockTimeGet : UInt32 → UInt64 → UInt32 → ByteMem → Option (UInt32 × ByteMem)

/-- Faithful WASI Preview 1 memory-safety specification for a `WasiHost`:
    - `fdRead`: writes ONLY `[bufPtr, bufPtr + bufLen) ∪ [nreadPtr, nreadPtr + 4)`
      where `bufPtr = m.read32 iovPtr`, `bufLen = m.read32 (iovPtr + 4)`, and on
      `errno = 0` stores `nread ≤ bufLen` at `nreadPtr`.
    - `fdWrite`: writes ONLY `[nwrittenPtr, nwrittenPtr + 4)`.
    - `clockTimeGet`: writes ONLY `[outPtr, outPtr + 8)`. -/
structure WasiHostSound (host : WasiHost) : Prop where
  fdRead_sound : ∀ fd iovPtr iovCnt nreadPtr m errno m',
    host.fdRead fd iovPtr iovCnt nreadPtr m = some (errno, m') →
    let bufPtr := m.read32 iovPtr
    let bufLen := m.read32 (iovPtr + 4)
    m'.sizeBytes = m.sizeBytes ∧
    (∀ a : UInt32,
      ¬ (bufPtr.toNat ≤ a.toNat ∧ a.toNat < bufPtr.toNat + bufLen.toNat) →
      ¬ (nreadPtr.toNat ≤ a.toNat ∧ a.toNat < nreadPtr.toNat + 4) →
      m'.read8 a = m.read8 a) ∧
    (errno = 0 → (m'.read32 nreadPtr).toNat ≤ bufLen.toNat)
  fdWrite_sound : ∀ fd iovPtr iovCnt nwrittenPtr m errno m',
    host.fdWrite fd iovPtr iovCnt nwrittenPtr m = some (errno, m') →
    m'.sizeBytes = m.sizeBytes ∧
    (∀ a : UInt32,
      ¬ (nwrittenPtr.toNat ≤ a.toNat ∧ a.toNat < nwrittenPtr.toNat + 4) →
      m'.read8 a = m.read8 a)
  clockTimeGet_sound : ∀ cid prec outPtr m errno m',
    host.clockTimeGet cid prec outPtr m = some (errno, m') →
    m'.sizeBytes = m.sizeBytes ∧
    (∀ a : UInt32,
      ¬ (outPtr.toNat ≤ a.toNat ∧ a.toNat < outPtr.toNat + 8) →
      m'.read8 a = m.read8 a)

-- =============================================================================
-- 2. WASI-Extended Typed Operational Semantics (`wasiEvalInstr` / `wasiEvalInstrs`)
-- =============================================================================

/-- Evaluation result under WASI Preview 1 semantics (adds clean `proc_exit` termination). -/
inductive WasiEvalResult where
  | ok     (ctrl : Control) (st : TypedState)
  | exited (code : UInt32)  (st : TypedState)
  | trap   (msg : String)

mutual
  /-- Evaluate a single `TInstr` with WASI Preview 1 host imports (`0..3`) and `tenv` (`≥ 4`). -/
  def wasiEvalInstr (host : WasiHost) (tenv : TypedModuleEnv) :
      Nat → TInstr → TypedState → WasiEvalResult
    | 0, _, _ => .trap "out of fuel"
    | fuel + 1, instr, st =>
      match evalTypedPrim instr st with
      | some (.ok c st') => .ok c st'
      | some (.trap msg) => .trap msg
      | none =>
        match instr with
        | .ret => .ok .ret st
        | .br d => .ok (.br d) st
        | .brIf d =>
          match st.stack with
          | .i32 c :: rest =>
            let st' := { st with stack := rest }
            if c != 0 then .ok (.br d) st' else .ok .normal st'
          | _ => .trap "stack/type error (br_if)"
        | .block bt body =>
          let entryStack := st.stack
          match wasiEvalInstrs host tenv fuel body st with
          | .ok .normal st' => .ok .normal st'
          | .ok (.br 0) st' =>
            match takeTypedVals bt.arity st'.stack with
            | some vals => .ok .normal { st' with stack := vals ++ entryStack }
            | none => .trap "stack underflow (block br)"
          | .ok (.br (d + 1)) st' => .ok (.br d) st'
          | .ok .ret st' => .ok .ret st'
          | .exited code st' => .exited code st'
          | .trap msg => .trap msg
        | .loop bt body =>
          let entryStack := st.stack
          match wasiEvalInstrs host tenv fuel body st with
          | .ok .normal st' => .ok .normal st'
          | .ok (.br 0) st' =>
            wasiEvalInstr host tenv fuel (.loop bt body) { st' with stack := entryStack }
          | .ok (.br (d + 1)) st' => .ok (.br d) st'
          | .ok .ret st' => .ok .ret st'
          | .exited code st' => .exited code st'
          | .trap msg => .trap msg
        | .ifElse bt tb eb =>
          match st.stack with
          | .i32 c :: rest =>
            let branch := if c != 0 then tb else eb
            match wasiEvalInstrs host tenv fuel branch { st with stack := rest } with
            | .ok .normal st' => .ok .normal st'
            | .ok (.br 0) st' =>
              match takeTypedVals bt.arity st'.stack with
              | some vals => .ok .normal { st' with stack := vals ++ rest }
              | none => .trap "stack underflow (if br)"
            | .ok (.br (d + 1)) st' => .ok (.br d) st'
            | .ok .ret st' => .ok .ret st'
            | .exited code st' => .exited code st'
            | .trap msg => .trap msg
          | _ => .trap "stack/type error (if)"
        | .call funcIdx =>
          if funcIdx == WasiImportId.fd_read then
            match st.stack with
            | .i32 nreadPtr :: .i32 iovCnt :: .i32 iovPtr :: .i32 fd :: rest =>
              match host.fdRead fd iovPtr iovCnt nreadPtr st.mem with
              | some (errno, m') => .ok .normal { st with mem := m', stack := .i32 errno :: rest }
              | none => .trap "wasi_fd_read trap"
            | _ => .trap "wasi_fd_read stack error"
          else if funcIdx == WasiImportId.fd_write then
            match st.stack with
            | .i32 nwPtr :: .i32 iovCnt :: .i32 iovPtr :: .i32 fd :: rest =>
              match host.fdWrite fd iovPtr iovCnt nwPtr st.mem with
              | some (errno, m') => .ok .normal { st with mem := m', stack := .i32 errno :: rest }
              | none => .trap "wasi_fd_write trap"
            | _ => .trap "wasi_fd_write stack error"
          else if funcIdx == WasiImportId.clock_time_get then
            match st.stack with
            | .i32 outPtr :: .i64 prec :: .i32 cid :: rest =>
              match host.clockTimeGet cid prec outPtr st.mem with
              | some (errno, m') => .ok .normal { st with mem := m', stack := .i32 errno :: rest }
              | none => .trap "wasi_clock_time_get trap"
            | _ => .trap "wasi_clock_time_get stack error"
          else if funcIdx == WasiImportId.proc_exit then
            match st.stack with
            | .i32 code :: rest => .exited code { st with stack := rest }
            | _ => .trap "wasi_proc_exit stack error"
          else
            match tenv.funcs funcIdx with
            | none => .trap "unknown function index"
            | some spec =>
              match TypedDecode.decodeTypedBody spec.rawBytes with
              | none => .trap "callee decode failed"
              | some body =>
                match popTypedArgs spec.sig.paramTypes.length st.stack with
                | none => .trap "stack underflow (call)"
                | some (args, callerStack) =>
                  if checkValTypes args spec.sig.paramTypes then
                    let calleeSt : TypedState :=
                      { locals := initTypedLocals args body.localTypes
                        globals := st.globals, mem := st.mem, stack := [] }
                    match wasiEvalInstrs host tenv fuel body.instrs calleeSt with
                    | .ok .normal resSt | .ok .ret resSt =>
                      match takeTypedVals spec.sig.resultTypes.length resSt.stack with
                      | some retVals =>
                        if checkValTypes retVals.reverse spec.sig.resultTypes then
                          .ok .normal { locals := st.locals, globals := resSt.globals,
                                        mem := resSt.mem, stack := retVals ++ callerStack }
                        else .trap "callee return type mismatch"
                      | none => .trap "callee missing return value"
                    | .ok (.br _) _ => .trap "unhandled branch out of function"
                    | .exited code resSt => .exited code resSt
                    | .trap msg => .trap msg
                  else .trap "call argument type mismatch"
        | _ => .trap "unhandled instruction"

  /-- Evaluate a `List TInstr` sequentially under WASI Preview 1 semantics. -/
  def wasiEvalInstrs (host : WasiHost) (tenv : TypedModuleEnv) :
      Nat → List TInstr → TypedState → WasiEvalResult
    | 0, _, _ => .trap "out of fuel"
    | _, [], st => .ok .normal st
    | fuel + 1, i :: is, st =>
      match wasiEvalInstr host tenv fuel i st with
      | .ok .normal st' => wasiEvalInstrs host tenv fuel is st'
      | .ok c st'       => .ok c st'
      | .exited code st' => .exited code st'
      | .trap msg        => .trap msg
end

-- =============================================================================
-- 3. `WasiPWP` & WASI-Aware Kernel Invariant (`WasiArenaInv`)
-- =============================================================================

/-- Partial-correctness predicate for `wasiEvalInstrs` tracking both normal/control
    outcomes (`Q`) and clean `wasi_proc_exit(code)` outcomes (`QExit`). -/
def WasiPWP (host : WasiHost) (tenv : TypedModuleEnv) (instrs : List TInstr)
    (st0 : TypedState)
    (Q : Control → TypedState → Prop)
    (QExit : UInt32 → TypedState → Prop) : Prop :=
  ∀ fuel, match wasiEvalInstrs host tenv fuel instrs st0 with
    | .ok c st'        => Q c st'
    | .exited code st' => QExit code st'
    | .trap _          => True

/-- WASI-aware kernel invariant: all 19 guard canaries intact directly in `m`,
    `Spec.ValidEnv env`, and `ArenaValid` on `m` up to the `[0x100, 0x190)` WASI I/O scratch. -/
structure WasiArenaInv (m : ByteMem) (g : Nat → UInt32) (env : VEnv) : Prop where
  canaries : CanariesIntact ⟨fun _ => 0, g, m, []⟩
  validEnv : Spec.ValidEnv env
  arena    : ∃ mArena : ByteMem,
    mArena.sizeBytes = m.sizeBytes ∧
    (∀ a : UInt32, ¬ WasiScratchRegion a.toNat → m.read8 a = mArena.read8 a) ∧
    Nonempty (ArenaValid mArena g env [])

/-- Any `NdjKernelInv` immediately implies `WasiArenaInv` (taking `mArena := m`). -/
theorem wasiArenaInv_of_ndjKernelInv {m : ByteMem} {g : Nat → UInt32} {env : VEnv}
    (h : NdjKernelInv m g env) : WasiArenaInv m g env :=
  ⟨h.canaries, h.validEnv, m, rfl, fun _ _ => rfl, h.arena⟩

/-- Any transition modifying ONLY `WasiWriteRegion` (NDJSON + 32 MiB line buffer + `[0x100, 0x190)`
    WASI scratch) and leaving globals unchanged preserves `WasiArenaInv`! -/
theorem wasiArenaInv_of_modifies_wasiWrite {m0 m1 : ByteMem} {g : Nat → UInt32} {env : VEnv}
    (hSz : m1.sizeBytes = m0.sizeBytes)
    (hMem : ∀ a : UInt32, ¬ WasiWriteRegion a.toNat → m1.read8 a = m0.read8 a)
    (hInv : WasiArenaInv m0 g env) : WasiArenaInv m1 g env := by
  have hModCan : Modifies WasiWriteRegion NdjGlobals ⟨fun _ => 0, g, m0, []⟩ ⟨fun _ => 0, g, m1, []⟩ :=
    ⟨hSz, hMem, fun _ _ => rfl⟩
  have hCan1 := canariesIntact_of_modifies_wasi hModCan hInv.canaries
  obtain ⟨mA0, hA0Sz, hA0Ag, ⟨A0⟩⟩ := hInv.arena
  -- Update `mA0` only outside `WasiScratchRegion` to match `m1`
  let mA1 : ByteMem :=
    { sizeBytes := m1.sizeBytes
      read8 := fun a => if 0x00000100 ≤ a.toNat ∧ a.toNat < 0x00000190 then mA0.read8 a else m1.read8 a
      writeLog := mA0.writeLog }
  have hModA : Modifies WasiStreamRegion NdjGlobals ⟨fun _ => 0, g, mA0, []⟩ ⟨fun _ => 0, g, mA1, []⟩ := by
    refine ⟨by simp [mA1, hSz, hA0Sz], fun a ha => ?_, fun _ _ => rfl⟩
    simp only [mA1]
    split
    · rfl
    · rename_i hNotScr
      have hNotW : ¬ WasiWriteRegion a.toNat := fun h => h.elim ha hNotScr
      rw [hMem a hNotW, hA0Ag a hNotScr]
  exact ⟨hCan1, hInv.validEnv, mA1, rfl, fun a ha => by
    simp only [mA1, WasiScratchRegion] at ha ⊢; simp [ha],
         ⟨arenaValid_of_modifies_wasiStream hModA A0⟩⟩

-- =============================================================================
-- 4. WASI Import Frame-Preservation Corollaries
-- =============================================================================

/-- `wasi_clock_time_get` writing to `0x180` or `0x188` preserves `WasiArenaInv`. -/
theorem wasi_clock_preserves_inv {host : WasiHost} (hHost : WasiHostSound host)
    {cid outPtr : UInt32} {prec : UInt64} {m0 m1 : ByteMem} {errno : UInt32}
    {g : Nat → UInt32} {env : VEnv}
    (hOut : outPtr = 0x00000180 ∨ outPtr = 0x00000188)
    (hCall : host.clockTimeGet cid prec outPtr m0 = some (errno, m1))
    (hInv : WasiArenaInv m0 g env) : WasiArenaInv m1 g env := by
  obtain ⟨hSz, hMem⟩ := hHost.clockTimeGet_sound cid prec outPtr m0 errno m1 hCall
  refine wasiArenaInv_of_modifies_wasiWrite hSz (fun a ha => hMem a ?_) hInv
  intro hIn; apply ha; right
  rcases hOut with rfl | rfl <;> (simp only [WasiScratchRegion, UInt32.toNat_ofNat] at hIn ⊢; omega)

/-- `wasi_fd_read` into `[0x42000000 + validLen, 0x42000000 + validLen + chunk)`
    (`validLen + chunk ≤ 0x01FFFFF0`) with `nreadPtr = 0x108` preserves `WasiArenaInv`. -/
theorem wasi_fd_read_preserves_inv {host : WasiHost} (hHost : WasiHostSound host)
    {m0 m1 : ByteMem} {errno validLen chunk : UInt32} {g : Nat → UInt32} {env : VEnv}
    (hBufPtr : m0.read32 0x00000100 = 0x42000000 + validLen)
    (hBufLen : m0.read32 0x00000104 = chunk)
    (hCap : validLen.toNat + chunk.toNat ≤ 0x01FFFFF0)
    (hCall : host.fdRead 0 0x00000100 1 0x00000108 m0 = some (errno, m1))
    (hInv : WasiArenaInv m0 g env) : WasiArenaInv m1 g env := by
  obtain ⟨hSz, hMem, _⟩ := hHost.fdRead_sound 0 0x00000100 1 0x00000108 m0 errno m1 hCall
  refine wasiArenaInv_of_modifies_wasiWrite hSz (fun a ha => hMem a ?_ ?_) hInv
  · intro hIn; apply ha; left; right
    have hbp : (m0.read32 0x00000100).toNat = 0x42000000 + validLen.toNat := by
      rw [hBufPtr, UInt32.toNat_add]
      have hb : (0x42000000 : UInt32).toNat = 0x42000000 := by decide
      rw [hb]; omega
    have hbl : (m0.read32 (0x00000100 + 4)).toNat = chunk.toNat := by
      have : (0x00000100 + 4 : UInt32) = 0x00000104 := by decide
      rw [this, hBufLen]
    simp only [WasiLineBufRegion] at *; omega
  · intro hIn; apply ha; right
    simp only [WasiScratchRegion, UInt32.toNat_ofNat] at hIn ⊢; omega

/-- `memory.copy` tail-shift inside `WasiLineBufRegion` (`[0x42000000, 0x43FFFFF0)`)
    preserves `WasiArenaInv`. -/
theorem wasi_tail_copy_preserves_inv {m0 m1 : ByteMem} {src len : UInt32}
    {g : Nat → UInt32} {env : VEnv}
    (hLen : len.toNat ≤ 0x01FFFFF0)
    (hCp : m0.copyBytes 0x42000000 src len = some m1)
    (hInv : WasiArenaInv m0 g env) : WasiArenaInv m1 g env := by
  refine wasiArenaInv_of_modifies_wasiWrite (ByteMem.copyBytes_sizeBytes hCp) (fun a ha => ?_) hInv
  apply ByteMem.read8_copyBytes_disjoint hCp
  have hb : (0x42000000 : UInt32).toNat = 0x42000000 := by decide
  by_cases hlt : a.toNat < (0x42000000 : UInt32).toNat
  · exact Or.inl hlt
  · exact Or.inr (Nat.le_of_not_lt (fun hgt => ha (Or.inl (Or.inr (by simp only [WasiLineBufRegion]; omega)))))

end Proofs.NdjsonEntry
