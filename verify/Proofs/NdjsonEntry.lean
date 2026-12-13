import Proofs.NdjsonEntry.Regions
import Proofs.NdjsonEntry.IdMaps
import Proofs.NdjsonEntry.Lexer
import Proofs.NdjsonEntry.Dispatch
import Proofs.NdjsonEntry.ParseDecl
import Proofs.NdjsonEntry.LineToAddDecl

/-!
  `Proofs.NdjsonEntry` — Wave 23–24 (`E5` NDJSON Entry-Loop & `$chk_add_decl` Wiring).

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
    for `$ndj_parse_lvl_pair`, `$ndj_parse_decl_one`, and `$check_ndjson`.
  - `Proofs.NdjsonEntry.ParseDecl` (Wave 24 `E5`): `NdjIdMapsValid` soundness against
    `ArenaValid` (`$ndj_lvl_get`, `$ndj_expr_get`), exact `rfl`-decoded wrapper refinement
    of `$add_{axiom,def,thm,opaque}` (`spec_249`..`spec_252`) to `$chk_add_decl`,
    `$ndj_parse_decl` (`spec_339`, 113 B) dispatch, and `ParsedCoreDecl` validation.
  - `Proofs.NdjsonEntry.LineToAddDecl` (Wave 24 `E5`): End-to-end NDJSON → `$chk_add_decl`
    soundness wiring (**`ndj_parsed_decl_chk_add_decl_sound`**,
    **`ndj_parse_decl_core_sound`**, **`ndj_process_line_core_decl_sound`**,
    **`check_ndjson_core_decl_sound`**) preserving `ArenaValid` + all 19 guard canaries
    and extending `Spec.ValidEnv`.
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
