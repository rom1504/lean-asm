import Proofs.Completeness.DeclComplete

/-!
  `Proofs.Completeness` — Wave 23 Completeness v1: Bounded-Resource Core DTT Acceptance.

  Barrel module re-exporting all Completeness v1 results across 7 focused submodules:
  - `Proofs.Completeness.Budget`: explicit, transparent `ArenaBudget` resource headroom
    (`lvlNeed`, `exprNeed`, `declNeed`), syntactic cost functions, and `postInit_arenaBudget`.
  - `Proofs.Completeness.LevelAlloc`: total-correctness `WasmTriple` for real compiled
    Wasm32 `$level_intern` (func 29, `rawBody_level_intern`) handling arbitrary linear
    probing (both cache hits and misses, zero hash-collision assumptions).
  - `Proofs.Completeness.AllocState`: inductive `CompleteState`, real Wasm32 `IngestExec`,
    and **`level_ingest_complete`** (structural induction over ALL 5 `VLevel` constructors).
  - `Proofs.Completeness.AllocComplete`: total-correctness `$expr_alloc_node` (`spec_52`)
    and **`expr_ingest_complete`** (structural induction over ALL 9 Core DTT `VExpr`
    constructors: `bvar`, `fvar`, `sort`, `app`, `lam`, `forallE`, `letE`, `proj`, `mdata`).
  - `Proofs.Completeness.DeclHelpers`: direct bytecode `WasmTriple`s for all non-typing
    phases of `$chk_add_decl` (`$chk_name_hash`, `$env_find` miss, `$chk_is_closed`,
    `$chk_lparams_unique`, `$chk_expr_lparams_ok`, `$env_insert`).
  - `Proofs.Completeness.DeclStep`: `CoreDttDecl`, minimal explicit
    `TypingCompletenessContracts`, and total-correctness `chk_add_decl_complete_triple`.
  - `Proofs.Completeness.DeclComplete`: **`chk_add_decl_step_complete`**,
    **`decl_ingest_and_accept_complete`**, **`env_completeness`**, and flagship
    **`kernel_init_completeness`** (multi-declaration bounded-resource completeness
    starting directly from `postKernelInit`).
-/

namespace Proofs.Completeness

-- Flagship completeness theorems are directly in `Proofs.Completeness`:
-- • `Proofs.Completeness.level_ingest_complete`
-- • `Proofs.Completeness.expr_ingest_complete`
-- • `Proofs.Completeness.decl_ingest_and_accept_complete`
-- • `Proofs.Completeness.env_completeness`
-- • `Proofs.Completeness.kernel_init_completeness`

end Proofs.Completeness
