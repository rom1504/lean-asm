# Wave 21 Report — Proof Architecture & Build-Speed Refactor

**Goal**: Eliminate the multi-minute Lean 4 elaboration bottleneck (~26 min full `lake build`, 7–8 min single-file rebuild on `ArenaAlloc.lean`, >60 s on `DeclAlloc.lean`) with **zero TCB compromise**, **zero weakened theorems**, and **zero new axioms**.

**Frozen Wasm Binary**: `build/lean_kernel_wasi.wasm` (`112,813 B` / `110.2 KiB`, `WASM_SHA256 = 00140e69d5d352ca170d5bd9209e6d50fdc4433171322b5abfda029c59c4d4fa`).

---

## Headline Measured Speedups (8-thread Xeon E3-1245 V2)

| Metric | Wave 20 (Before) | Wave 21 (After) | Speedup |
|---|---:|---:|---:|
| **Clean full `lake build` (`verify/`)** | **~26 min** | **2 min 10 s** (`2m6.8s` + `3.6s` = 250 parallel jobs, **6.7× CPU utilization**) | **~12× faster** |
| **`Proofs/ArenaAlloc` single-file edit** | **7–8 min** (5,060 LOC / 24 MB `.olean`) | **2.66 s** (`MkCompound.lean`) | **~160× faster** |
| **`Proofs/SubstRec` single-file edit** | **~2 min** (2,311 LOC / 8.1 MB `.olean`) | **1.77 s** (`LetMData.lean`) | **~68× faster** |
| **`VerticalSoundnessF2/F3` single-file edit** | **3–4 min** (6,863 LOC / 41 MB `.olean`) | **4.83 s** (`AddDecl.lean` → `VerticalSoundnessF3`) | **~45× faster** |
| **`LevelOrder` / `ParAcyclicity` single-file edit** | **~45 s** (7,279 LOC / 24 MB `.olean`) | **2.0 s** (`GeqCoreChunk6` / `EnvFind`) | **~22× faster** |
| **`Proofs/DeclAlloc.lean` (`$whnf_eval` decode)** | **16.98 s** (`maxRecDepth 65536`) | **3.59 s** (0 `maxRecDepth`) | **4.7× faster** |
| **`Wasm.VCG` tactic execution (`VCGDemo.lean`)** | **5.75 s** (`dsimp` 485 ms, `simp` 1.66 s) | **1.51 s** (`dsimp` 56.5 ms, `simp` 612 ms) | **3.81× faster** |
| **`set_option maxHeartbeats` overrides** | **5** (up to `1,600,000`) | **0** (hard-enforced in `make gate`) | **Eliminated** |
| **Largest refactored proof `.olean`** | **47 MB** (`AllKernelBytes`) / **24 MB** (`ArenaAlloc`) | **8.13 MB** (`Chunk05`) / **6.77 MB** (`VerticalF2Split/AddDecl`) | **3.5×–5.8× smaller** |

---

## Track-by-Track Summary (All 5 Tracks Merged Conflict-Free)

1. **Track 1 — Fast Chunked Bytecode Decoding, Split `Generated/` & Perf Gate (`99629e9`)**
   - Added composable partial-decoding & unrolled-skip primitives (`decodePrefix`, `decodeInstrs_of_decodePrefix`, `skipSteps8`, `dropFast`) in `verify/Wasm/Decode.lean`.
   - Refactored `decode_whnf_eval_prefix` in `verify/Proofs/DeclAlloc.lean` (**16.98 s → 3.59 s**, removed `maxRecDepth 65536`, replaced hardcoded `.call <n>` with `FuncId.<name>`).
   - Split 47 MB `verify/Generated/AllKernelBytes.lean` into 7 parallel `verify/Generated/Bytes/Chunk00..06.lean` modules (`5.89–8.13 MB` each) + thin facade.
   - Exported all **409** named Wasm functions into `Generated.Vertical.FuncId` via `verify/extract_all.py`; updated `verify/check_sync.py` to validate all 12 generated modules.
   - Added `verify/check_proof_perf.py` and wired it (plus a hard `0 maxHeartbeats` gate) into `Makefile` `gate`.

2. **Track 2 — Split `ArenaAlloc` & `SubstRec` Monoliths (`7336f90`)**
   - Split `ArenaAlloc.lean` (5,060 LOC → 32 LOC facade) into **12 parallel submodules** under `verify/Proofs/ArenaAlloc/` and `SubstRec.lean` (2,311 LOC → 21 LOC facade) into **7 parallel submodules** under `verify/Proofs/SubstRec/` (decoupled from `ArenaAlloc`).
   - Eliminated all 3 `maxHeartbeats` overrides (`1200000`, `800000`, `1600000`) and all hardcoded `.call <n>` literals.
   - Clean parallel build: **118.7 s → 58.5 s**; single-file edit: **2.66 s / 1.77 s**.

3. **Track 3 — Split `VerticalSoundnessF2/F3` & Flatten Serial DAG (`e85b4b1`)**
   - Split all 7 Vertical monoliths (`VerticalLeaf`, `VerticalMid`, `VerticalF2`, `VerticalF2Entry`, `VerticalF3`, `VerticalSoundnessF2`, `VerticalSoundnessF3`) into **37 modular submodules** + thin re-export facades.
   - Flattened the serial Vertical import chain so F2, F3, Leaf, and Mid modules compile concurrently across 8 cores (**~7–8 min → 59.0 s** clean parallel; **4.83 s** single-file edit).
   - Factored the 866-line `eval_chk_add_decl_f3_sound` into 4 per-phase helper lemmas, eliminating `maxHeartbeats 1600000`, and replaced all hardcoded `.call <n>` literals.

4. **Track 4 — Split `LevelOrder` & `ParAcyclicity` Monoliths (`e4de57c`)**
   - Split `LevelOrder.lean` (4,114 LOC → 16 LOC facade) into **11 parallel submodules** and `ParAcyclicity.lean` (3,165 LOC → 13 LOC facade) into **8 submodules** (decoupled `ParAcyclicity` from `LevelOrder`).
   - Factored `par_loop_tags_8_11` into 4 per-tag lemmas, eliminating `maxHeartbeats 1600000`, and replaced all hardcoded `.call <n>` literals.
   - Clean parallel build: **45 s → 26 s**; single-file edit: **2.0 s**.

5. **Track 5 — `Wasm.VCG` Anti-Bloat & Tactic Speedup (`27b07ba`)**
   - Replaced the 46-branch linear `first | apply wp_...` macro with O(1) head-dispatched `wasmStepOne` + worklist-driven `wasmVcgDriver` in `verify/Wasm/VCG.lean`.
   - Fixed the `<;> try wasm_bounds` continuation bug, eliminated bare `simp` inside tactic macros, and added `let`-binding raw store rules (`wp_i32Store*_raw*_let`) plus reusable `UInt32` address lemmas in `verify/Wasm/Hoare.lean`.
   - `Proofs/VCGDemo.lean` tactic execution: **5.75 s → 1.51 s (3.81× faster)**, `dsimp`: **8.58× faster**, `simp`: **2.71× faster**.

---

## Gate Verification (`make gate LAKE=/home/ai/.elan/bin/lake`)
- `verify/check_sync.py`: **SYNC OK** across all 12 modules in `verify/Generated/`.
- `0` `sorry` and **`0` `set_option maxHeartbeats`** across `verify/`.
- `lake build`: **250 / 250 jobs PASS**.
- `verify/check_axioms.py`: **151 / 151 audited theorems PASS**, strictly within `{propext, Classical.choice, Quot.sound}`.
- `tests/test_arena.py`: **28/28 PASS**; `harness/bench_pure_wasm.py`: **6/6 MATCH, 0 DIVERGE**.
