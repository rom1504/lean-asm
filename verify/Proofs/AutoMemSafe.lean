import Wasm.SymExec
import Generated.AllKernelBytes
import Kernel

/-!
  `Proofs.AutoMemSafe` — Automated Unified Byte-Addressed Frame-Preservation &
  Canary-Preservation Verification across **151 real Wasm32 functions** (8,015 bytes)
  in `build/lean_kernel_wasi.wasm`!

  Applies `Wasm.SymExec.regionSafeList_uncond_sound` and `Wasm.SymExec.regionSafeList_sound`
  directly to the exact extracted bytecode of `build/lean_kernel_wasi.wasm`
  (`Generated.All.allKernelEnv`) over the single unified byte-addressed `ByteMem` model,
  completely proved with **ZERO custom axioms** (pure kernel reduction via `decide`/`rfl`).

  Protected regions (`coreAndCanaryRegions`):
  - All 7 core read-only arena segments:
    String `[0x00010000, 0x01FFFFFC)`, Name `[0x02000000, 0x03FFFFFC)`,
    Level `[0x05000000, 0x05FFFFFC)`, Expr Seg 0 `[0x06800000, 0x327FFFFC)`,
    Decl `[0x32800000, 0x347FFFFC)`, Env HT `[0x34800000, 0x34FFFFFC)`,
    Expr Seg 1 `[0x62800000, 0x7FFFFFFC)`
  - All 19 canary 4-byte words in `Kernel.canaryAddrs`

  Verified sets:
  1. `coreFrameUncondIds`: **144 / 417** real kernel functions (**7,694** bytes),
     proved **unconditionally** frame- & canary-preserving for ALL `fuel`, ALL `args`,
     ALL `globals`, and ALL initial `ByteMem`s.
  2. `coreFrameArenaIds`: **149 / 417** real kernel functions (**7,954** bytes),
     adding stack/VM-code-emitter functions under the 3 standard work-stack/VM-buffer
     pointer invariants (`g_sp_a`, `g_sp_b`, `vm_code_ptr`).
  Union of both sets: **151 / 417** distinct auto-verified functions (**8,015** bytes).
-/

namespace Proofs.AutoMemSafe

open Wasm Wasm.SymExec Generated.All Kernel

private theorem list_all_append {α : Type} (p : α → Bool) (l1 l2 : List α)
    (h1 : l1.all p = true) (h2 : l2.all p = true) : (l1 ++ l2).all p = true := by
  rw [List.all_append, h1, h2]; rfl

/--
  The 7 core read-only kernel arena segments (2,048 MiB layout from `wat/00_header.wat`)
  that MUST remain unmodified during reduction, cache updates, error recording,
  local-context pushes, and work-stack manipulation.
-/
def coreReadOnlyArenas : List (Nat × Nat) := [
  (0x00010000, 0x01FFFFFC), -- String Arena
  (0x02000000, 0x03FFFFFC), -- Name Arena
  (0x05000000, 0x05FFFFFC), -- Level Arena
  (0x06800000, 0x327FFFFC), -- Expr Arena Seg 0
  (0x32800000, 0x347FFFFC), -- Decl Arena
  (0x34800000, 0x34FFFFFC), -- Env HT
  (0x62800000, 0x7FFFFFFC)  -- Expr Arena Seg 1
]

/-- All 19 canary 4-byte word intervals `[c, c + 4)` in `Kernel.canaryAddrs`. -/
def canaryRegions : List (Nat × Nat) :=
  canaryAddrs.map (fun c => (c.toNat, c.toNat + 4))

/-- Combined protected regions: all 7 core read-only arena segments + all 19 canary words. -/
def coreAndCanaryRegions : List (Nat × Nat) :=
  coreReadOnlyArenas ++ canaryRegions

/-- Standard arena pointer bounds for Work Stack A (`g_sp_a`), Work Stack B (`g_sp_b`),
    and VM code buffer (`vm_code_ptr`). -/
def arenaGlobalBounds : List (Nat × Nat × Nat) := [
  (8,  0x3A000000, 0x3AFFFFF4), -- $g_sp_a
  (9,  0x3B000000, 0x3BFFFFF4), -- $g_sp_b
  (57, 0x3BA00000, 0x3BAFFFF4)  -- $vm_code_ptr
]

-- =============================================================================
-- 1. Unconditionally Frame- & Canary-Preserving Set (144 Functions, Zero Preconditions)
-- =============================================================================

private def coreUncondChunk0 : List Nat :=
  [4, 5, 6, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 32, 33]

private def coreUncondChunk1 : List Nat :=
  [37, 38, 44, 45, 48, 49, 51, 56, 57, 58, 77, 78, 79, 89, 90, 93, 111, 112]

private def coreUncondChunk2 : List Nat :=
  [113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 128, 129, 132, 133, 134, 135]

private def coreUncondChunk3 : List Nat :=
  [136, 137, 138, 139, 140, 141, 142, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158]

private def coreUncondChunk4 : List Nat :=
  [159, 160, 161, 179, 180, 183, 189, 193, 198, 199, 208, 209, 210, 211, 212, 213, 214, 215]

private def coreUncondChunk5 : List Nat :=
  [216, 219, 220, 221, 225, 232, 233, 240, 241, 260, 263, 273, 275, 285, 287, 289, 291, 293]

private def coreUncondChunk6 : List Nat :=
  [297, 298, 299, 300, 301, 302, 303, 310, 343, 344, 345, 348, 349, 350, 371, 372, 374, 375]

private def coreUncondChunk7 : List Nat :=
  [376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 403, 404, 406, 409, 412]

/-- All **144** functions unconditionally preserving all 7 core read-only arena segments
    AND all 19 canary words over the unified byte-addressed `ByteMem` model. -/
def coreFrameUncondIds : List Nat :=
  coreUncondChunk0 ++ coreUncondChunk1 ++ coreUncondChunk2 ++ coreUncondChunk3 ++
  coreUncondChunk4 ++ coreUncondChunk5 ++ coreUncondChunk6 ++ coreUncondChunk7

private abbrev coreUncondPred : Nat → Bool := fun f => coreFrameUncondIds.contains f

set_option maxRecDepth 8192 in
private theorem coreUncond_chk0 :
    coreUncondChunk0.all (checkRegionFunc coreAndCanaryRegions [] allKernelEnv coreUncondPred) = true := by decide

set_option maxRecDepth 8192 in
private theorem coreUncond_chk1 :
    coreUncondChunk1.all (checkRegionFunc coreAndCanaryRegions [] allKernelEnv coreUncondPred) = true := by decide

set_option maxRecDepth 8192 in
private theorem coreUncond_chk2 :
    coreUncondChunk2.all (checkRegionFunc coreAndCanaryRegions [] allKernelEnv coreUncondPred) = true := by decide

set_option maxRecDepth 8192 in
private theorem coreUncond_chk3 :
    coreUncondChunk3.all (checkRegionFunc coreAndCanaryRegions [] allKernelEnv coreUncondPred) = true := by decide

set_option maxRecDepth 8192 in
private theorem coreUncond_chk4 :
    coreUncondChunk4.all (checkRegionFunc coreAndCanaryRegions [] allKernelEnv coreUncondPred) = true := by decide

set_option maxRecDepth 8192 in
private theorem coreUncond_chk5 :
    coreUncondChunk5.all (checkRegionFunc coreAndCanaryRegions [] allKernelEnv coreUncondPred) = true := by decide

set_option maxRecDepth 8192 in
private theorem coreUncond_chk6 :
    coreUncondChunk6.all (checkRegionFunc coreAndCanaryRegions [] allKernelEnv coreUncondPred) = true := by decide

set_option maxRecDepth 8192 in
private theorem coreUncond_chk7 :
    coreUncondChunk7.all (checkRegionFunc coreAndCanaryRegions [] allKernelEnv coreUncondPred) = true := by decide

theorem checkRegionSafeList_coreUncond :
    checkRegionSafeList coreAndCanaryRegions [] allKernelEnv coreFrameUncondIds = true := by
  unfold checkRegionSafeList coreFrameUncondIds
  exact list_all_append _ _ _
    (list_all_append _ _ _
      (list_all_append _ _ _
        (list_all_append _ _ _
          (list_all_append _ _ _
            (list_all_append _ _ _
              (list_all_append _ _ _ coreUncond_chk0 coreUncond_chk1)
              coreUncond_chk2)
            coreUncond_chk3)
          coreUncond_chk4)
        coreUncond_chk5)
      coreUncond_chk6)
    coreUncond_chk7

/--
  **Unified Byte-Addressed Core-Arena & Canary Preservation Theorem (Unconditional)**:
  Every one of the **144** functions in `coreFrameUncondIds` (7,694 bytecode bytes),
  executed on its exact raw Wasm32 bytecode under the unified byte-addressed `ByteMem`
  semantics (`byteExecRaw`), NEVER writes to any byte inside the 7 core read-only arena
  segments or any of the 19 canary words, preserving both `read8` and `read32` — with
  ZERO preconditions!
-/
theorem auto_core_arenas_preserved_uncond :
    ∀ fidx ∈ coreFrameUncondIds, ∃ spec, allKernelEnv fidx = some spec ∧
      ∀ fuel args globals mem retVals globals' mem',
        byteExecRaw allKernelEnv fuel spec.rawBytes args globals mem = some (retVals, globals', mem') →
        ByteMemSafeTransition coreAndCanaryRegions mem mem' :=
  regionSafeList_uncond_sound coreAndCanaryRegions allKernelEnv coreFrameUncondIds checkRegionSafeList_coreUncond

-- =============================================================================
-- 2. Arena-Pointer-Invariant Frame- & Canary-Preserving Set (149 Functions)
-- =============================================================================

private def coreArenaChunk0 : List Nat :=
  [4, 5, 6, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 32, 33]

private def coreArenaChunk1 : List Nat :=
  [37, 38, 44, 45, 48, 49, 51, 56, 57, 58, 77, 78, 79, 90, 93, 111, 112, 113]

private def coreArenaChunk2 : List Nat :=
  [114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 128, 129, 132, 133, 134, 135, 136]

private def coreArenaChunk3 : List Nat :=
  [137, 138, 139, 140, 141, 142, 144, 146, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158]

private def coreArenaChunk4 : List Nat :=
  [159, 160, 161, 179, 180, 183, 189, 193, 198, 199, 208, 209, 210, 211, 212, 213, 214, 215, 216]

private def coreArenaChunk5 : List Nat :=
  [217, 219, 220, 221, 225, 232, 233, 240, 260, 263, 273, 275, 277, 285, 287, 289, 291, 293]

private def coreArenaChunk6 : List Nat :=
  [297, 298, 299, 300, 301, 302, 303, 310, 343, 344, 345, 348, 349, 350, 371, 372, 374, 375]

private def coreArenaChunk7 : List Nat :=
  [376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 403, 404, 406, 409, 412]

/-- All **149** functions preserving all 7 core read-only arena segments + all 19 canaries
    under the 3 work-stack/VM-code pointer invariants (`arenaGlobalBounds`). -/
def coreFrameArenaIds : List Nat :=
  coreArenaChunk0 ++ coreArenaChunk1 ++ coreArenaChunk2 ++ coreArenaChunk3 ++
  coreArenaChunk4 ++ coreArenaChunk5 ++ coreArenaChunk6 ++ coreArenaChunk7

private abbrev coreArenaPred : Nat → Bool := fun f => coreFrameArenaIds.contains f

set_option maxRecDepth 8192 in
private theorem coreArena_chk0 :
    coreArenaChunk0.all (checkRegionFunc coreAndCanaryRegions arenaGlobalBounds allKernelEnv coreArenaPred) = true := by decide

set_option maxRecDepth 8192 in
private theorem coreArena_chk1 :
    coreArenaChunk1.all (checkRegionFunc coreAndCanaryRegions arenaGlobalBounds allKernelEnv coreArenaPred) = true := by decide

set_option maxRecDepth 8192 in
private theorem coreArena_chk2 :
    coreArenaChunk2.all (checkRegionFunc coreAndCanaryRegions arenaGlobalBounds allKernelEnv coreArenaPred) = true := by decide

set_option maxRecDepth 8192 in
private theorem coreArena_chk3 :
    coreArenaChunk3.all (checkRegionFunc coreAndCanaryRegions arenaGlobalBounds allKernelEnv coreArenaPred) = true := by decide

set_option maxRecDepth 8192 in
private theorem coreArena_chk4 :
    coreArenaChunk4.all (checkRegionFunc coreAndCanaryRegions arenaGlobalBounds allKernelEnv coreArenaPred) = true := by decide

set_option maxRecDepth 8192 in
private theorem coreArena_chk5 :
    coreArenaChunk5.all (checkRegionFunc coreAndCanaryRegions arenaGlobalBounds allKernelEnv coreArenaPred) = true := by decide

set_option maxRecDepth 8192 in
private theorem coreArena_chk6 :
    coreArenaChunk6.all (checkRegionFunc coreAndCanaryRegions arenaGlobalBounds allKernelEnv coreArenaPred) = true := by decide

set_option maxRecDepth 8192 in
private theorem coreArena_chk7 :
    coreArenaChunk7.all (checkRegionFunc coreAndCanaryRegions arenaGlobalBounds allKernelEnv coreArenaPred) = true := by decide

theorem checkRegionSafeList_coreArena :
    checkRegionSafeList coreAndCanaryRegions arenaGlobalBounds allKernelEnv coreFrameArenaIds = true := by
  unfold checkRegionSafeList coreFrameArenaIds
  exact list_all_append _ _ _
    (list_all_append _ _ _
      (list_all_append _ _ _
        (list_all_append _ _ _
          (list_all_append _ _ _
            (list_all_append _ _ _
              (list_all_append _ _ _ coreArena_chk0 coreArena_chk1)
              coreArena_chk2)
            coreArena_chk3)
          coreArena_chk4)
        coreArena_chk5)
      coreArena_chk6)
    coreArena_chk7

/--
  **Unified Byte-Addressed Core-Arena & Canary Preservation Theorem (Arena-Invariant)**:
  Every one of the **149** functions in `coreFrameArenaIds` (7,954 bytecode bytes)
  preserves all 7 core read-only arena segments + all 19 canary words AND
  `GlobalsSat arenaGlobalBounds` over `ByteMem` (`byteExecRaw`).
-/
theorem auto_core_arenas_preserved_arena :
    ∀ fidx ∈ coreFrameArenaIds, ∃ spec, allKernelEnv fidx = some spec ∧
      ∀ fuel args globals mem retVals globals' mem',
        GlobalsSat arenaGlobalBounds globals →
        byteExecRaw allKernelEnv fuel spec.rawBytes args globals mem = some (retVals, globals', mem') →
        ByteMemSafeTransition coreAndCanaryRegions mem mem' ∧ GlobalsSat arenaGlobalBounds globals' :=
  regionSafeList_sound coreAndCanaryRegions arenaGlobalBounds allKernelEnv coreFrameArenaIds checkRegionSafeList_coreArena

/-- Exact unified `ByteMem` verified counts. -/
theorem core_frame_uncond_count : coreFrameUncondIds.length = 144 := by rfl
theorem core_frame_arena_count : coreFrameArenaIds.length = 149 := by rfl

def coreFrameAllIds : List Nat :=
  coreFrameUncondIds ++ coreFrameArenaIds.filter (fun f => !coreFrameUncondIds.contains f)

set_option maxRecDepth 16384 in
theorem core_frame_all_count : coreFrameAllIds.length = 151 := by rfl

set_option maxRecDepth 16384 in
theorem core_frame_all_body_bytes :
    coreFrameAllIds.foldl (fun acc f => acc + funcByteLen f) 0 = 8015 := by rfl

end Proofs.AutoMemSafe
