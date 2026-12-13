import Proofs.Completeness.DeclComplete
import Proofs.Completeness.QuotProjInduct
import Proofs.Completeness.NdjsonComplete
import Proofs.Completeness.AuditDischarge

/-!
  `Proofs.Completeness` — Completeness v1 & Wave 24 Completeness v2 (`C2`):
  Bounded-Resource Acceptance Completeness.

  Barrel module re-exporting all Completeness results across 9 focused submodules:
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
  - `Proofs.Completeness.CoreTypingComplete` (Wave 25 `C1`): `SubVerticalNonTyping`,
    mechanical zero-axiom `subVertical_allKernelEnv`, monotone `ArenaMono`, and
    real-bytecode completeness for `$ensure_sort` (eliminating `hlvlSigned`),
    `$chk_count_lam_forall`, `$level_is_zero`, `$chk_infer_sort`,
    `$chk_require_def_eq_types`, `$chk_check_type`, and `$chk_verify_decl_pair`.
  - `Proofs.Completeness.DeclStep`: `CoreDttDecl`, relaxed monotone
    `TypingCompletenessContractsMono` (over `ArenaMono` + `ArenaBudget`) + legacy
    `TypingCompletenessContracts`, and total-correctness `chk_add_decl_complete_triple`.
  - `Proofs.Completeness.DeclComplete`: **`chk_add_decl_step_complete_mono`**,
    **`decl_ingest_and_accept_complete_mono`**, **`env_completeness_mono`**, flagship
    **`kernel_init_completeness_mono`**, and backwards-compatible wrappers.
  - `Proofs.Completeness.AuditDischarge` (Wave 25 `C1`): real-bytecode `allKernelEnv`
    discharges (`ensureSortComplete_sort_mono_allKernelEnv`,
    `inferTypeComplete_cache_hit_mono_allKernelEnv`,
    `verifyPairComplete_nonlam_mono_allKernelEnv`,
    `kernel_init_completeness_mono_allKernelEnv`) and candid `C1` audit.
  - `Proofs.Completeness.QuotProjInduct` (Wave 24 `C2`): bounded-resource completeness for
    `Proj` expressions, `Quot` declarations (`spec_253` `$chk_insert_quot_decl` &
    `spec_257` `$add_quot`), and basic inductives `Unit`/`Bool`/`Nat` (`spec_279`
    `$chk_validate_type_decl` + `Spec.ValidInductStrict`).
  - `Proofs.Completeness.NdjsonComplete` (Wave 24 `C2`): bounded-resource NDJSON line &
    stream ingestion/acceptance completeness (**`ndjson_decl_line_complete`**,
    **`ndjson_stream_completeness`**, **`kernel_init_ndjson_completeness`**).
-/

namespace Proofs.Completeness

-- Flagship completeness theorems are directly in `Proofs.Completeness`:
-- • `Proofs.Completeness.level_ingest_complete`
-- • `Proofs.Completeness.expr_ingest_complete`
-- • `Proofs.Completeness.decl_ingest_and_accept_complete`
-- • `Proofs.Completeness.env_completeness`
-- • `Proofs.Completeness.kernel_init_completeness`

end Proofs.Completeness
