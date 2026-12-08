# `lean-asm`

**`lean-asm`** is a research project with a single long-term objective: building a **minimal, high-performance, formally verified, self-hosting proof checker** for dependent type theory (targeting Lean 4's kernel logic), implemented directly in machine-level languages (WebAssembly and x86-64 assembly).

---

## Research Objective

Proof assistants rest on a small trusted kernel that checks every theorem. In practice, kernels are either fast but unverified, or formally verified only as abstract functional models far removed from the machine code that actually executes.

`lean-asm` aims to close that gap completely. Its permanent objectives are four mathematical properties:

1. **Soundness** — Every declaration accepted by the executable is mathematically valid under the specified dependent type theory and explicitly permitted axioms.
2. **Completeness** — Every valid declaration in the supported fragment can be accepted, subject to explicit, documented resource limits (memory, fuel, stack depth).
3. **Executable Correctness** — The correctness proofs apply directly to the **actual executable bytes** under faithful machine semantics, not merely to an abstract high-level model or unverified source translation.
4. **Self-Verification** — The kernel can check the formal correctness proofs of its own implementation and certify future versions, bootstrapped from an independently trusted verifier.

---

## Philosophy & Design Principles

### Durable Specifications, Replaceable Implementations

Specifications and machine-checked guarantees are permanent; implementations are disposable. Once an executable's soundness and completeness are tied mechanically to its bytes, the implementation behind the specification can be freely rewritten, specialized, and aggressively optimized without weakening trust.

A formally verified, self-hosting kernel enables an **autonomous improvement loop**: generating candidate low-level implementations, proving their correctness against the durable specification, benchmarking them on real mathematical corpora, and selecting faster or smaller executables — including certified improvements to the kernel itself.

### Guiding Principles

- **Minimality** — Keep the trusted computing base (TCB), runtime dependencies, and binary footprint as small as possible. Avoid unnecessary languages, runtimes, garbage collectors, and abstraction layers.
- **Independence** — Express the kernel directly in portable or native machine-level representations (hand-written WAT/Wasm32 and zero-libc x86-64 assembly) with explicit linear-memory layouts.
- **Compositional Verification** — Structure proofs modularly over a single unified machine memory model using compositional Hoare logic and verification condition generation, avoiding monolithic proofs and fragile solver heuristics.
- **Selective Reuse** — Build on the strongest existing foundational research (such as [Lean4Lean](https://github.com/digama0/lean4lean) for Lean 4's metatheory and kernel specification) rather than reinventing well-studied type-theoretic foundations.
- **Radical Honesty** — Maintain a strict binary boundary between proven guarantees and open obligations. Avoid misleading coverage metrics, vacuous theorems, and hidden correctness assumptions.

---

## Current Status: Proven Guarantees vs. Open Obligations

The authoritative, machine-audited ledger of verification obligations lives in [**`verify/OBLIGATIONS.md`**](verify/OBLIGATIONS.md). Every obligation is strictly binary: **`DISCHARGED`** (zero `sorry`, zero unproven callee hypotheses, zero axioms outside `{propext, Classical.choice, Quot.sound}`, mechanically bound to the exact Wasm SHA-256) or **`OPEN`**.

**We do not yet claim end-to-end soundness of the full kernel.** The table below separates what is formally discharged today from what remains open.

### Discharged Today (Bound to `build/lean_kernel_wasi.wasm`)

- **Unified Byte-Addressed Wasm32 Semantics (`Wasm.ByteMem`)** — Single byte-level linear memory and operational semantics (`verify/Wasm/`), with concrete non-vacuous execution tests and differential validation against `wasmtime`.
- **Zero-TCB Compositional Hoare Logic & VCG** — Sound weakest-precondition calculus (`Wasm.Hoare`, `Wasm.VCG`) with region frame rules, loops, calls, `memory.copy`/`memory.fill`, `i64`, and `call_indirect`.
- **Mechanical Bytecode Binding & Axiom Gate** — `verify/extract_all.py` and `verify/check_sync.py` bind all generated Lean bytecode tables to the exact `SHA-256` of `build/lean_kernel_wasi.wasm`; `verify/check_axioms.py` enforces `{propext, Classical.choice, Quot.sound}`, zero `sorry`, and zero `maxHeartbeats` overrides across the entire proof suite.
- **Specification Sanity & Regression Suite** — Concrete typing/reduction proofs and metatheoretic substitution/abstraction roundtrip lemmas in `verify/Spec/SpecTests.lean`.
- **Initialization, Arena, & Universe Level Soundness** — Formal proofs directly over extracted Wasm32 bytecode for kernel initialization and guard canaries (`InitValid`), arena allocation and hash-consing across all expression/level constructors (`ArenaAlloc`), universe level ordering and equivalence (`LevelOrder`), recursive closed-term substitution (`SubstRec`), and automated frame/canary safety for 136 of 405 Wasm functions (`AutoMemSafe`).
- **Zero-Contract Fragment F2 & Inductive Fragment F3 Slices** — Zero-hypothesis bytecode soundness for `$add_axiom`, `$add_def`, and `$add_thm` on Fragment F2 (`VerticalSoundnessF2`), plus an inductive multi-declaration theorem (`Init → AddDecl* → ValidEnv`) over Core DTT in Fragment F3 (`VerticalSoundnessF3`, modulo 4 open sub-checker contracts).

### Open Obligations

- **Full Core DTT & Lean4Lean Parity** — Discharging Fragment F3's remaining 4 sub-checker contracts (`$is_def_eq`, `$infer_type` for `App`/binders/`Let`), full `$whnf`/`$is_def_eq` soundness, `Proj`, inductives, recursors, quotients, and closing remaining specification parity gaps against Lean4Lean (`S0`, `E1`–`E4`).
- **End-to-End WASI/NDJSON Entry Point** — Connecting `_start` and the NDJSON streaming loop to `exit 0 → ValidEnv` (`V2`, `E5`).
- **Completeness** — Proving that every valid declaration within explicit resource bounds is accepted.
- **Self-Verification** — Exporting `verify/` and checking the kernel's own correctness proofs using `lean-asm` itself.
- **Native Code & Lowering Verification** — Extending machine-level proofs to the zero-libc `x86-64` executable and/or verified lowering from Wasm32.

---

## Implementations Snapshot

All implementations share a zero-GC, bump-allocated linear-memory arena architecture and consume `lean4export` NDJSON streams:

| Target | Source | Output Binary | Approximate Size | Notes |
| :--- | :--- | :--- | ---: | :--- |
| **WebAssembly (WASI)** | `wat/*.wat` | `build/lean_kernel_wasi.wasm` | ~110 KiB | Canonical verification target; AOT-compiled via `wasmtime`. |
| **Native (`wasm2c`)** | `build/lean_kernel_wasi.wasm` + `native/` | `build/lean-asm-wasm2c` | ~268 KiB | Checks 2.48 GB Mathlib (`CentralLimitTheorem`, 397k decls) in ~20 s (`-j 8`). |
| **Pure `x86-64` Assembly** | `x86_64/*.s` | `x86_64/build/lean-asm-x86` | ~74.5 KiB | Zero-libc standalone ELF; checks 1.50 GB Mathlib (`Deriv`, 300k decls) in ~10.6 s (`-j 8`). |

For detailed benchmark history, hardware studies, and per-wave progress, see [`report/`](report/) and [`design/`](design/).

---

## Quick Start & Verification Gate

### Build Executables

```bash
# Build WASI .wasm, Wasmtime AOT .cwasm, native wasm2c binary, and zero-libc x86-64 ELF
make wasi aot native x86
```

### Run Formal Verification & Full Integration Gate

```bash
# Check SHA-256 bytecode sync, zero sorry, Lean 4 proof build, and strict axiom allowlist
make verify

# Full mandatory gate: rebuilds all targets, runs formal verification + proof perf checks,
# zero maxHeartbeats check, arena unit tests, and differential conformance checks
make gate
```

---

## Repository Layout

- [`wat/`](wat/) — Modular hand-written WebAssembly Text (WAT) kernel (`00_header.wat` through `09_par.wat`).
- [`x86_64/`](x86_64/) — Hand-written, zero-libc x86-64 Linux assembly kernel and microbenchmark labs.
- [`native/`](native/) — Minimal WASI C shim and runtime glue for the `wasm2c` native build.
- [`verify/`](verify/) — Lean 4 formal verification suite:
  - `Spec/` — Dependent type theory specification (`TypeTheory.lean`) and semantic regression tests (`SpecTests.lean`).
  - `Wasm/` — Byte-addressed Wasm32 syntax, decoder, operational semantics (`ByteMem`), Hoare logic, and VCG.
  - `Generated/` — SHA-256-bound bytecode tables generated by `extract_all.py`.
  - `Proofs/` — Modular machine-level soundness, memory safety, arena, level, substitution, and vertical slice proofs.
  - [`OBLIGATIONS.md`](verify/OBLIGATIONS.md) — Binary status ledger of all specification and implementation obligations.
- [`spec/`](spec/) — Linear memory map, node encodings, and internal ABI specifications.
- [`harness/`](harness/) — Differential conformance runners, benchmarking tools, and fuzzers.
- [`tests/`](tests/) — Arena unit tests, negative soundness tests, and targeted microbenchmarks.
- [`design/`](design/) & [`report/`](report/) — Architecture notes, opportunity studies, and historical wave reports.
