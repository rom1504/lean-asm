/-
  `Proofs.ArenaAlloc` — Cache-Miss & Arena-Allocation Soundness over `Wasm.ByteMem`.

  Thin re-export barrel module. Submodules compile in parallel under `Proofs/ArenaAlloc/`:
  - `Common.lean`: shared stepping, region, `UInt32`, and VCG helpers
  - `LevelExtend.lean`: `ValidNewLevel`, `ArenaValid.extendLevel`
  - `LevelIntern.lean`: `$level_intern` (func 29) loop & alloc-branch evaluation
  - `LevelMkSucc.lean`: `level_intern_miss_sound`, `level_mk_succ_miss_sound`
  - `ExprExtend.lean`: `ArenaValid.of_hit_mod`, `ValidNewExpr`, `ArenaValid.extendExpr`
  - `ExprHelpers.lean`: `$hash_mix`, `$u32_max`, `$expr_live_count`, `$expr_span_count`,
    `$expr_get_has_lp`, `$expr_set_has_lp`, `$expr_node_eq`
  - `ExprAllocCompute.lean`: `$expr_alloc_node` Phase 1 (`expr_alloc_compute_triple`)
  - `ExprAllocNode.lean`: `$expr_alloc_node` Phase 3 (`expr_alloc_write_triple`, `expr_alloc_node_sound`)
  - `ExprIntern.lean`: `$expr_intern` (func 55) hit & miss soundness
  - `UnaryCached.lean`: `$expr_mk_unary_cached` (func 63) miss triple
  - `MkBVarSort.lean`: `$expr_mk_bvar` (64), `$expr_mk_sort` (66) miss soundness
  - `MkCompound.lean`: `$expr_mk_lam` (72), `$expr_mk_forall` (73), `$expr_mk_let` (74),
    `$expr_mk_proj` (78), `$expr_mk_mdata` (79) miss soundness
-/

import Proofs.ArenaAlloc.Common
import Proofs.ArenaAlloc.LevelExtend
import Proofs.ArenaAlloc.LevelIntern
import Proofs.ArenaAlloc.LevelMkSucc
import Proofs.ArenaAlloc.ExprExtend
import Proofs.ArenaAlloc.ExprHelpers
import Proofs.ArenaAlloc.ExprAllocCompute
import Proofs.ArenaAlloc.ExprAllocNode
import Proofs.ArenaAlloc.ExprIntern
import Proofs.ArenaAlloc.UnaryCached
import Proofs.ArenaAlloc.MkBVarSort
import Proofs.ArenaAlloc.MkCompound
