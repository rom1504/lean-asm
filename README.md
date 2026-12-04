# lean-asm

A hand-written WebAssembly (WAT) implementation of the Lean 4 kernel, designed for zero-GC, linear-memory arena performance, deterministic benchmarking, and full conformance against `lean4export`.

## Architecture

- `spec/` — Linear memory map, `u32` node encodings, and internal WAT function ABI.
- `wat/` — Modular hand-written WAT sources linked into a single `.wasm` module:
  - `00_header.wat` — Shared linear memory, globals, bump allocators, and debug canaries.
  - `01_core.wat` — Track 1: `Name`, `Level`, `Expr` arenas, hash-consing, level algebra, `instantiate`/`lift`.
  - `02_reduce.wat` — Track 2: Iterative `whnf`, `isDefEq`, lazy delta, eta, proof irrelevance, K-like reduction.
  - `03_checker.wat` — Track 3: `inferType`, `Environment`, declarations, inductives, and `Quot`.
  - `04_io.wat` — Track 4: Binary/export ingestion and public Wasm ABI.
- `harness/` — Track 4: WAT assembler/linker, Wasmtime runner, fuel benchmarks, differential oracle, and mutation fuzzer.
- `tests/` — Micro-exports, adversarial negative soundness tests, and targeted microbenchmarks.
