# Wave 21 Design — Proof Architecture & Build-Speed Refactor

**Goal**: Eliminate the multi-minute Lean 4 elaboration bottleneck identified after Wave 20 (~26 min full `lake build`, 7–8 min single-file rebuild on `ArenaAlloc.lean`, >60 s on 440-line `DeclAlloc.lean`) without weakening a single theorem or adding any axioms.

**Frozen Wasm Binary**: No `wat/`, `native/`, or `x86_64/` changes in Wave 21 (`WASM_SHA256 = 00140e69d5d352ca170d5bd9209e6d50fdc4433171322b5abfda029c59c4d4fa`).

## Root Causes Addressed
1. **Giant monoliths** (`ArenaAlloc.lean` 5,060 LOC / 24 MB `.olean`, `LevelOrder.lean` 4,114 LOC, `VerticalSoundnessF2.lean` 3,527 LOC, `VerticalSoundnessF3.lean` 3,336 LOC, `ParAcyclicity.lean` 3,165 LOC, `SubstRec.lean` 2,311 LOC) kill incremental caching and serialize `lake build` on 1 core.
2. **Kernel `rfl` decoding of huge `List UInt8` bytecodes** (228 `decodeBody ... := rfl` proofs, e.g. 2,798-byte `$whnf_eval` requiring `maxRecDepth 65536`; 47 MB `AllKernelBytes.olean` + 17 MB `VerticalBytes.olean`).
3. **Quadratic term & proof-term blowup** from hundreds of `decide`/`omega`/bare `simp` calls over deeply nested `ByteMem`/`setAt` state terms (5 `set_option maxHeartbeats` overrides up to `1600000`).
4. **Serial import chains** (`VerticalCore → Leaf → Mid → F2 → F2Entry → SoundnessF2 → F3 → SoundnessF3`) starving 8-thread parallelism.
5. **Hardcoded numeric `.call <idx>`** causing cross-file churn whenever `wat/` functions are added or removed.

## Parallel Tracks (Zero File Overlap)
- **Track 1 — Fast Chunked Bytecode Decoding, Split `Generated/`, `FuncId` & Perf Gate**
  - Owns: `verify/Wasm/Decode.lean`, `verify/extract_all.py`, `verify/check_sync.py`, `verify/Generated/*`, `verify/Proofs/DeclAlloc.lean`, `verify/check_proof_perf.py`.
  - Add chunked/composable decoding lemmas (`decodeInstrs_append` / `decodeBody` chunk helpers) in `Wasm/Decode.lean` and refactor `DeclAlloc.lean`'s `$whnf_eval` decoding (**>60 s → <5 s**, remove `maxRecDepth 65536`).
  - Split `AllKernelBytes.lean` into per-WAT-module `Generated/Bytes/*.lean` (thin re-export in `AllKernelBytes.lean`), and export complete `FuncId.<name>` constants in `Generated/VerticalBytes.lean`.
  - Add `verify/check_proof_perf.py` (checks per-file LOC cap, zero `maxHeartbeats` overrides, zero raw `.call <n>` in proofs, and `.olean` bloat).
- **Track 2 — Split `ArenaAlloc.lean` (5,060 LOC) & `SubstRec.lean` (2,311 LOC)**
  - Owns: `verify/Proofs/ArenaAlloc.lean` → `verify/Proofs/ArenaAlloc/*.lean` (~10 files, 300–500 LOC each) + `verify/Proofs/SubstRec.lean` → `verify/Proofs/SubstRec/*.lean` (~5 files).
  - Thin re-exports in `ArenaAlloc.lean` and `SubstRec.lean` preserving all exported theorem names/types.
  - Eliminate all `maxHeartbeats` overrides (`1200000`, `800000`, `1600000`), abstract intermediate `ByteMem` states (`let`), factor repeated `UInt32` arithmetic lemmas, replace hardcoded `.call <n>` with `Generated.Vertical.FuncId.<name>`.
- **Track 3 — Split `VerticalSoundnessF2/F3` & Flatten Serial Vertical DAG**
  - Owns: `verify/VerticalSoundnessF2.lean`, `verify/VerticalSoundnessF3.lean`, `verify/Proofs/Vertical{Leaf,Mid,F2,F2Entry,F3}.lean` → modular submodules under `verify/Proofs/VerticalF2Split/*.lean` and `verify/Proofs/VerticalF3Split/*.lean` (~300–500 LOC each).
  - Thin re-exports in `VerticalSoundnessF2.lean` / `VerticalSoundnessF3.lean` preserving every audited theorem name/type.
  - Flatten the serial import chain for 8-core `lake build` parallelism, remove `maxHeartbeats 1600000`, replace hardcoded `.call <n>` with `Generated.Vertical.FuncId.<name>`.
- **Track 4 — Split `LevelOrder.lean` (4,114 LOC) & `ParAcyclicity.lean` (3,165 LOC)**
  - Owns: `verify/Proofs/LevelOrder.lean` → `verify/Proofs/LevelOrder/*.lean`, `verify/Proofs/ParAcyclicity.lean` → `verify/Proofs/ParAcyclicity/*.lean`.
  - Split into ~300–550 LOC modules with thin re-exports, eliminate `maxHeartbeats 1600000` in `ParAcyclicity.lean`, replace hardcoded `.call <n>` with `FuncId.<name>`.
- **Track 5 — `Wasm.VCG` Anti-Bloat & Tactic Speedup**
  - Owns: `verify/Wasm/VCG.lean`, `verify/Wasm/Hoare.lean`, `verify/Proofs/VCGDemo.lean`.
  - Make `wasm_step` / `wasm_vcg` `let`-bind intermediate `ByteMem`/`locals`/`globals` states to prevent exponential term growth, replace bare `simp` inside tactics with targeted `simp only [...]` + pre-proved `UInt32` address lemmas, and benchmark before/after with `lake env lean --profile`.

## Hard Exit Gate
- `make gate LAKE=/home/ai/.elan/bin/lake` passes (`SYNC OK`, `0 sorry`, `151/151` audited theorems in `{propext, Classical.choice, Quot.sound}`, `28/28` arena, `6/6` diff).
- Measured clean `lake build` (`-j 8`): **<4 min** (down from ~26 min).
- Single-file edit rebuild on refactored proof modules: **<15 s**.
- **0** `set_option maxHeartbeats` overrides across `verify/`.
- **0** hardcoded integer `.call <n>` literals in proof files (excluding `Wasm/` semantics & `VCGDemo` toy snippets).
