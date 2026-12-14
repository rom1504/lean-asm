import Wasm.Syntax
import Wasm.Decode
import Wasm.Eval
import Wasm.SymExec
import Wasm.SymExecPost
import Wasm.Hoare
import Wasm.VCG
import Wasm.TypedEval
import Wasm.TypedBridge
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
import Spec.SpecTests
import Proofs.ExprCore
import Proofs.SubstSound
import Generated.VerticalBytes
import Proofs.ByteSteps
import Proofs.VerticalCore
import Proofs.InitValid
import Proofs.VerticalLeaf
import Proofs.VerticalMid
import Proofs.ArenaAlloc
import Proofs.SubstRec
import VerticalSoundness
import Proofs.VerticalF2
import Proofs.VerticalF2Entry
import Proofs.DeclAlloc
import VerticalSoundnessF2
import Proofs.VerticalF3
import VerticalSoundnessF3
import Proofs.SubstAbstract
import Proofs.InferAppBinder
import Proofs.WhnfDefEqSound
import Proofs.KernelWitness
import Proofs.CoreDttSound
import Proofs.Completeness
import Proofs.E4InductQuot
import Proofs.NdjsonEntry
import Proofs.NdjsonEntry.SymPostDemos
import Proofs.NdjsonEntry.VerifyEndToEnd
import Proofs.NdjsonEntry.WasiStartClosed
import Proofs.NdjsonEntry.ParseLineCallees
import Proofs.WhnfDefEqSound.DefEqCachedPwpn
import Proofs.WhnfDefEqSound.RealDefEqCorePwpn
import Proofs.VerifyProfile.Init
import Proofs.VerifyProfile.CoreDttKnot
import Proofs.VerifyProfile.CoreDttClosed
import Proofs.ExprSeg12
import Proofs.SubstRec.SubstLevelsSound
import Proofs.Completeness.CoreDttClosedComplete
import WasmToX86
import Proofs.VCGDemo
import Proofs.Audit.Wave24Audit

/-!
  `Verify` — Top-level entry point for the `lean-asm` Formal Verification Suite.

  Importing `Verify` compiles and checks all mechanically-tied proofs over the
  single unified byte-addressed `Wasm.ByteMem` semantics and the exact compiled
  Wasm32 bytecode of `build/lean_kernel_wasi.wasm` (SHA-256 bound via
  `verify/extract_all.py` and verified by `verify/check_sync.py`):
  - `Proofs.SetError`      (`$set_error`)
  - `Proofs.CacheEpoch`    (`$cache_epoch_for`, `$cache_epoch_valid`)
  - `Proofs.AuxAlloc`      (`$aux_alloc`)
  - `Proofs.Lctx`          (`$lctx_push`, `$lctx_pop`)
  - `Proofs.LevelZero`     (`$level_is_zero`, `$hash_mix`, `$u32_max`)
  - `Proofs.MemorySafety`  (`$get_error`, `$clear_error`, `$write_canaries`, `$check_canaries`,
                            `$bump_cache_epoch`, `$lctx_get_type`, `$lctx_get_val`,
                            `$aux_mark`, `$aux_reclaim`, `$expr_get_has_lp`,
                            `$expr_set_has_lp`, `$str_intern`)
  - `Proofs.LevelAlgebra`  (`$level_get_base`, `$level_get_offset`, `$level_is_nonzero`,
                            `$lvl_list_eq`, `$level_mk_max`, `$level_mk_imax`)
  - `Proofs.AutoMemSafe`   (151 functions / 8,015 bytecode bytes automated `ByteMem` frame safety)
  - `Proofs.LevelOrder`    (`$level_is_geq_core`, `$level_is_geq`, `$level_is_equiv`,
                            `$level_mk_succ_n`)
  - `Proofs.ParAcyclicity` (`$par_expr_decls_lt`, `$chk_spb_push`, `$chk_expr_tag/a/b/c/d`)
  - `Proofs.ExprCore`      (`$chk_expr_*`, `$r2_expr_*`, `$chk_is_closed`)
  - `Proofs.SubstSound`    (`$r2_subst_bvar_leaf`, `$expr_lift_bvars`, `$expr_instantiate1`,
                            `$expr_instantiate_rev`, `$r2_inst_rev_closed`, `$expr_abstract1`,
                            `$r2_abstract_range`)
-/
