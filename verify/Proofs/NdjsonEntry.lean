import Proofs.NdjsonEntry.Regions
import Proofs.NdjsonEntry.IdMaps
import Proofs.NdjsonEntry.Lexer
import Proofs.NdjsonEntry.Dispatch

/-!
  `Proofs.NdjsonEntry` — Wave 23 Track 5 (`E5` NDJSON Entry-Loop Kickoff).

  Umbrella module combining:
  - `Proofs.NdjsonEntry.Regions`: NDJSON scratch/error regions & globals,
    disjointness from all 19 kernel canaries (`canaryBytes_disjoint_ndjWriteRegion`),
    and master frame preservation (`canariesIntact_of_modifies_ndj`,
    `arenaValid_of_modifies_ndj`).
  - `Proofs.NdjsonEntry.IdMaps`: Exact `rfl`-decoded `WasmTriple` bytecode proofs
    for `$ndj_err`, `$get_ndjson_decls_checked`, `$ndj_lvl_get`/`set`,
    `$ndj_name_get`/`set`, and `$ndj_expr_get`/`set`.
  - `Proofs.NdjsonEntry.Lexer`: Exact `rfl`-decoded `WasmTriple` bytecode proofs
    for `$ndj_peek`, `$ndj_expect`, `$ndj_obj_next`, and `$ndj_read_{name,lvl,expr}`.
  - `Proofs.NdjsonEntry.Dispatch`: Exact `rfl`-decoded `WasmTriple` bytecode proofs
    for `$ndj_parse_lvl_pair` (bridging `[l1, l2]` to `$level_mk_max`/`$level_mk_imax`),
    `$ndj_parse_decl_one` (dispatching axiom/def/thm/opaque/quot/inductive into
    `ExecKernel`), and `$check_ndjson` (top-level public Wasm export -> `ExecKernel`).
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Kernel Spec Proofs.VerticalCore

/-- Master NDJSON safety corollary: any NDJSON helper transition satisfying
    `Modifies NdjWriteRegion NdjGlobals` preserves both `CanariesIntact` and
    `ArenaValid` (same `lvlValid`, `denoteLevel`, `exprValid`, `denoteExpr`). -/
theorem ndj_preserves_canaries_and_arena {st0 st1 : ByteState} {env : VEnv} {lctx : VLctx}
    (hMod : Modifies NdjWriteRegion NdjGlobals st0 st1)
    (hCan : CanariesIntact st0)
    (hArena : Nonempty (ArenaValid st0.mem st0.globals env lctx)) :
    CanariesIntact st1 ∧ Nonempty (ArenaValid st1.mem st1.globals env lctx) :=
  ⟨canariesIntact_of_modifies_ndj hMod hCan,
   let ⟨A⟩ := hArena; ⟨arenaValid_of_modifies_ndj hMod A⟩⟩

end Proofs.NdjsonEntry
