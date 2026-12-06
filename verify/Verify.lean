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

/-!
  `Verify` — Top-level entry point for the `lean-asm` Formal Verification Suite.

  Importing `Verify` compiles and checks all mechanically-tied proofs over the
  actual compiled Wasm32 bytecode of `build/lean_kernel_wasi.wasm`:
  - `Proofs.SetError`   (`$set_error`)
  - `Proofs.CacheEpoch` (`$cache_epoch_for`, `$cache_epoch_valid`)
  - `Proofs.AuxAlloc`   (`$aux_alloc`)
  - `Proofs.Lctx`       (`$lctx_push`, `$lctx_pop`)
  - `Proofs.LevelZero`  (`$level_is_zero`, `$hash_mix`, `$u32_max`)
-/
