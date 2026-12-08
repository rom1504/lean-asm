/-
  Verify.Proofs.SubstRec — E1: Full Recursive Substitution & Cache Epoch Soundness
  ================================================================================

  Thin re-export barrel module. Submodules compile in parallel under `Proofs/SubstRec/`:
  - `Cache.lean`: L2 Subst Cache region, `SubstCacheValid`, `ArenaExt`, `ArenaValid.of_subst_cache_mod`
  - `CacheTriples.lean`: `$subst_next_epoch` (80), `$subst_cache_get` (81), `$subst_cache_put` (82)
  - `Common.lean`: `SubstCtorContract`, `ArgsValid`, `$r2_subst_bvar_leaf` (130), inline cache helpers
  - `RecHelpers.lean`: `decode_spec_131`, `wp_r2_inst_prefix`, child-call helpers
  - `AppLamForall.lean`: `r2_inst_case_leaf`, `r2_inst_case_app`, `r2_inst_case_lam`, `r2_inst_case_forallE`
  - `LetMData.lean`: `r2_inst_case_letE`, `r2_inst_case_proj`, `r2_inst_case_mdata`
  - `RecMain.lean`: flagship `r2_inst_rev_closed_rec_triple`
-/

import Proofs.SubstRec.Cache
import Proofs.SubstRec.CacheTriples
import Proofs.SubstRec.Common
import Proofs.SubstRec.RecHelpers
import Proofs.SubstRec.AppLamForall
import Proofs.SubstRec.LetMData
import Proofs.SubstRec.RecMain
