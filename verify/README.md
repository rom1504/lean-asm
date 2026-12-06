# `verify/` — Formal Verification Foundation & Self-Verification Loop

A zero-Mathlib, pure Lean 4 (`v4.36.0`) formal verification suite mechanically tied to the **exact compiled Wasm32 bytecode** of `build/lean_kernel_wasi.wasm`.

## Architecture

| File | Role |
| :--- | :--- |
| `verify/extract_wasm.py` | Parses `build/lean_kernel_wasi.wasm` (Code + `name` sections + SHA-256), generates `Generated/KernelBytes.lean`, checks for binary drift (`--check`), and reports coverage (`--stats`). |
| `verify/Generated/KernelBytes.lean` | Auto-generated raw `List UInt8` function bodies, Wasm function/global indices, and binary SHA-256. |
| `verify/Wasm/Syntax.lean` | Minimal Wasm32 instruction AST for the `lean-asm` kernel subset. |
| `verify/Wasm/Decode.lean` | 100% total, kernel-reducible pure-Lean Wasm32 binary decoder (ULEB128, SLEB128, local vectors, structured control/i32 opcodes). |
| `verify/Wasm/Eval.lean` | Fuel-indexed Wasm32 operational semantics with explicit linear-memory bounds checking, `Mem.writeLog` / `Mem.NewWritesSatisfy`, and real bytecode decoding on `Instr.call`. |
| `verify/Kernel.lean` | Binds `kernelEnv` directly to `Generated.rawBody_*`, defines arena bounds and all 17 canary addresses, and proves by `rfl` that every extracted function body decodes cleanly. |
| `verify/Proofs/SetError.lean` | End-to-end memory safety & correctness of `$set_error` (writes only to `{0, 4, 8}`, never touches any canary). |
| `verify/Proofs/CacheEpoch.lean` | Two-epoch cache soundness on `$cache_epoch_for` and `$cache_epoch_valid` (even persistent vs. odd transient parity, non-collision across arbitrary global states, round-trip validity). |
| `verify/Proofs/AuxAlloc.lean` | Memory safety & bounds preservation of `$aux_alloc` (with real execution of `call $set_error` on OOM; arena stays strictly within `[base .. 0x327FFFF0]`, never reaching canary `0x327FFFFC`). |
| `verify/Proofs/Lctx.lean` | Memory safety & stack discipline of `$lctx_push` and `$lctx_pop` (with real execution of `call $set_error` on overflow; all 4 stores stay strictly within `[0x39000010 .. 0x39FFFF9F]`, never touching canaries `0x38FFFFFC`/`0x39FFFFFC` or any other canary; push/pop round-trip restores `g_lctx_sp`). |
| `verify/Proofs/LevelZero.lean` | Mathematical correctness of `$level_is_zero` against `MathLevel`, totality/purity/determinism/formula of `$hash_mix`, and upper-bound correctness of `$u32_max`. |
| `verify/Verify.lean` | Top-level entry point importing all proofs. |
| `verify/CheckAxioms.lean` | Prints axioms of all 15 main theorems (standard Lean axioms only; zero `sorry`, zero custom axioms). |

## Verified Functions & Coverage

9 / 369 defined Wasm functions (`2.44%`), 314 / 92,975 code-section bytes (`0.34%`):

1. `$set_error` (`func_idx=4`, 36 B) — `Proofs.SetError.set_error_safe`
2. `$cache_epoch_for` (`func_idx=12`, 36 B) — `Proofs.CacheEpoch.cache_epoch_for_spec`, `cache_epoch_no_collision`, `cache_epoch_for_always_valid`
3. `$cache_epoch_valid` (`func_idx=13`, 22 B) — `Proofs.CacheEpoch.cache_epoch_valid_spec`
4. `$aux_alloc` (`func_idx=14`, 47 B) — `Proofs.AuxAlloc.aux_alloc_spec`, `aux_alloc_mem_safe`
5. `$lctx_push` (`func_idx=16`, 96 B) — `Proofs.Lctx.lctx_push_mem_safe`, `lctx_push_pop_restores_sp`
6. `$lctx_pop` (`func_idx=17`, 17 B) — `Proofs.Lctx.lctx_pop_spec`, `lctx_push_pop_restores_sp`
7. `$level_is_zero` (`func_idx=32`, 5 B) — `Proofs.LevelZero.level_is_zero_correct`
8. `$hash_mix` (`func_idx=20`, 43 B) — `Proofs.LevelZero.hash_mix_spec`, `hash_mix_deterministic`
9. `$u32_max` (`func_idx=21`, 12 B) — `Proofs.LevelZero.u32_max_ge_both`

## Usage

```bash
# Check binary drift, build all proofs, verify 0 sorry & standard axioms, print coverage:
make verify

# Self-verification loop (export Verify via lean4export and check with lean-asm itself):
(cd verify && lake env ../corpora/lean4export/.lake/build/bin/lean4export Verify > /tmp/verify.ndjson)
./build/lean-asm-wasm2c < /tmp/verify.ndjson
./x86_64/build/lean-asm-x86 < /tmp/verify.ndjson
```

## Remaining Trusted Computing Base (TCB) Assumptions

1. **Extraction script (`verify/extract_wasm.py`)**: trusted to faithfully copy raw Wasm code-section bytes and `name`-section function/global indices from `build/lean_kernel_wasi.wasm` into `Generated/KernelBytes.lean`. (Verified against drift via `extract_wasm.py --check` and SHA-256 pinning.)
2. **Wasm32 semantics (`Wasm/Decode.lean`, `Wasm/Eval.lean`)**: trusted to accurately model the Wasm32 specification for the verified instruction subset (word-addressed 32-bit loads/stores, 2's-complement `UInt32` arithmetic, structured control flow). Byte-level unaligned aliasing is not modeled because all verified functions use 4-byte-aligned `i32.load`/`i32.store` only.
3. **Caller preconditions**:
   - `$aux_alloc`: `0 < base ≤ g_aux_ptr ≤ 0x327FFFF0` and non-wraparound `count_u32 < 0x33000000`.
   - `$lctx_push`: `g_lctx_sp < 1048570` (established by `$kernel_init` and preserved by `$lctx_push`/`$lctx_pop`) and `mem.sizeBytes ≥ 23552 * 65536`.
   - `$level_is_zero`: `LevelStore` invariant (`denote id = .zero ↔ id = 0`).
4. **Unverified kernel code**: the remaining 360 / 369 Wasm functions (reduction, definitional equality, type inference, inductive checking, NDJSON parsing), plus downstream compilation (`wasm2c`, `gcc`, `wasmtime`, and `native/wasi_shim.c`).
5. **Proof checker bootstrap**: Lean 4 (`v4.36.0`) elaborator/kernel + `lean4export` (independently cross-checked by `lean-asm-wasm2c` and `lean-asm-x86` in the self-verification loop).
