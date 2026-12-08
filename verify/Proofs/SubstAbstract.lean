/-
  `Proofs.SubstAbstract` — Full Recursive FVar-Range Abstraction Soundness from Real Wasm32 Bytecode.

  Thin re-export barrel module. Submodules compile in parallel under `Proofs/SubstAbstract/`:
  - `Spec.lean`: `abstractRangeAt`, `abstractRange`, FVar-free invariance, `abstract1At` equivalence,
    and `instantiate1At_abstractRangeAt_succ` (multi-binder inversion law for `HasType.lam`).
  - `Decode.lean`: `decode_spec_135` (`$r2_abstract_range_rec`), `decode_spec_136` (`$r2_abstract_range`),
    `wp_r2_abstract_prefix`, `wp_r2_abstract_pruned_child`.
  - `AppLamForall.lean`: `r2_abs_case_leaf`, `r2_abs_case_app`, `r2_abs_case_lam`, `r2_abs_case_forallE`.
  - `LetMData.lean`: `r2_abs_case_letE`, `r2_abs_case_proj`, `r2_abs_case_mdata`.
  - `RecMain.lean`: flagship `r2_abstract_range_rec_triple` and `r2_abstract_range_triple`.
-/

import Proofs.SubstAbstract.Spec
import Proofs.SubstAbstract.Decode
import Proofs.SubstAbstract.AppLamForall
import Proofs.SubstAbstract.LetMData
import Proofs.SubstAbstract.RecMain
