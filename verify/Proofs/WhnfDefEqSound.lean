import Proofs.WhnfDefEqSound.WhnfDecode
import Proofs.WhnfDefEqSound.WhnfCache
import Proofs.WhnfDefEqSound.WhnfCore
import Proofs.WhnfDefEqSound.WhnfZeta
import Proofs.WhnfDefEqSound.WhnfBeta
import Proofs.WhnfDefEqSound.DefEqLeaf
import Proofs.WhnfDefEqSound.DefEqStruct
import Proofs.WhnfDefEqSound.RealDefEqCore
import Proofs.WhnfDefEqSound.DefEqCached
import Proofs.WhnfDefEqSound.WhnfDelta
import Proofs.WhnfDefEqSound.WhnfProjIota
import Proofs.WhnfDefEqSound.DefEqEtaProofIrrel

/-!
  `Proofs.WhnfDefEqSound` — Wave 22 Track 4: Zero-Contract Wasm32 Bytecode Soundness
  for `$whnf` (Beta / Zeta / MData + WHNF Cache) and `$is_def_eq` (`DefEqCachedContract`).

  Submodules:
  - `WhnfDecode`: Fast composable decoding of the 2,798-byte `$whnf_eval` (183),
    `$whnf_core` (184), `$whnf` (187), `$r2_spa_push` (149), `$r2_rebuild_app` (152).
  - `WhnfCache`: `WhnfScratchRegion` & `ArenaValid` preservation, 2-way WHNF cache
    (`WhnfCacheValid`, `whnfCache_write_slot_preserves`), and leaf `WasmTriple`s.
  - `WhnfCore`: Zero-contract MData stripping directly on 2,798-byte `rawBody_whnf_eval`.
  - `WhnfZeta`: Zero-contract LetE Zeta reduction directly on 2,798-byte `rawBody_whnf_eval`.
  - `WhnfBeta`: Zero-contract Beta reduction directly on 2,798-byte `rawBody_whnf_eval`
    and unified `whnf_core_sound` over Fast-Path, MData, Beta, and Zeta.
  - `DefEqLeaf`: Real-bytecode proofs of `$r2_strip_mdata` (189), `$r2_level_is_equiv` (177),
    `$r2_levels_equiv` (178), and `$r2_def_eq_leaf` (193, `Sort` & `BVar`).
  - `DefEqStruct`: Real-bytecode proofs of `$r2_is_def_eq_spine` (192, `App` congruence)
    and `$r2_is_def_eq_binding` (200, `Lam` / `ForallE` congruence).
  - `RealDefEqCore`: Real-bytecode `PWP` soundness of the 1,098-byte `$r2_is_def_eq_core`
    (`spec_202`, `Generated.Decoded.body_r2_is_def_eq_core`) with zero-axiom `allKernelEnv`
    satisfiability (`allKernelEnv_satisfies_realDefEqCoreBytecodeEnv`).
  - `DefEqCached`: Real-bytecode `PWP` soundness of the 506-byte `$r2_is_def_eq_cached`
    (`spec_205`, `Generated.Decoded.body_r2_is_def_eq_cached`), 2-way DefEq cache write &
    LRU-copy preservation (`DefEqCacheValid`, `defEqCache_write_slot_preserves`,
    `defEqCache_copy_slot_preserves`), `0x38` budget guard & `g 37` framing, WHNF-assisted
    conversion (`whnf_def_eq_sound`), `defEqCachedContract_of_bytecode`, and top-level
    `is_def_eq_sound` / `is_def_eq_types_sound` with zero synthetic stubs.
-/
