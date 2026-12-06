import Wasm.Syntax
import Wasm.Decode
import Wasm.Eval
import Generated.KernelBytes
import Kernel
import Proofs.SetError
import Proofs.CacheEpoch
import Proofs.AuxAlloc
import Proofs.Lctx
import Proofs.LevelZero
import Proofs.MemorySafety
import Proofs.LevelAlgebra
import Proofs.AutoMemSafe
import Proofs.LevelOrder
import Proofs.ParAcyclicity
import Spec.TypeTheory
import Proofs.ExprCore
import Proofs.SubstSound
import Generated.VerticalBytes
import Proofs.ByteSteps
import Proofs.VerticalCore
import Proofs.VerticalLeaf
import Proofs.VerticalMid
import VerticalSoundness

/-!
  `Verify` — Top-level entry point for the `lean-asm` Formal Verification Suite.

  Importing `Verify` compiles and checks all mechanically-tied proofs over the
  actual compiled Wasm32 bytecode of `build/lean_kernel_wasi.wasm`
  (27 / 377 functions, 1,656 / 88,795 code-section bytes, 1.86%):
  - `Proofs.SetError`     (`$set_error`)
  - `Proofs.CacheEpoch`   (`$cache_epoch_for`, `$cache_epoch_valid`)
  - `Proofs.AuxAlloc`     (`$aux_alloc`)
  - `Proofs.Lctx`         (`$lctx_push`, `$lctx_pop`)
  - `Proofs.LevelZero`    (`$level_is_zero`, `$hash_mix`, `$u32_max`)
  - `Proofs.MemorySafety` (`$get_error`, `$clear_error`, `$write_canaries`, `$check_canaries`,
                           `$bump_cache_epoch`, `$lctx_get_type`, `$lctx_get_val`,
                           `$aux_mark`, `$aux_reclaim`, `$expr_get_has_lp`,
                           `$expr_set_has_lp`, `$str_intern`)
  - `Proofs.LevelAlgebra` (`$level_get_base`, `$level_get_offset`, `$level_is_nonzero`,
                           `$lvl_list_eq`, `$level_mk_max`, `$level_mk_imax`)
-/
