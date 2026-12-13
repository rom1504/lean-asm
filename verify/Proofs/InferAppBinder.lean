import Proofs.InferAppBinder.BinderBytecode
import Proofs.InferAppBinder.AppBytecode
import Proofs.InferAppBinder.InferProj

/-!
  `Proofs.InferAppBinder` — Real-Bytecode `PWP` & `WasmTriple` Soundness for
  `$chk_infer_app` (func 234), `$chk_infer_binder` (func 240), `$chk_infer_lam` (func 241),
  and `$chk_infer_forall` (func 242), plus all their verified callees:
  - `$r2_inst_rev_closed` (func 132 -> `Proofs.SubstRec`) — ZERO assumed substitution
  - `$r2_abstract_range` (func 136 -> `Proofs.SubstAbstract`) — ZERO assumed abstraction
  - `$chk_inst_if_loose` (func 235), `$chk_require_def_eq_types` (func 237),
    `$chk_app_check_dom` (func 233), `$r2_lctx_restore` (func 120), `$chk_lctx_cleanup` (func 239),
    `$ensure_sort` (func 226), `$chk_infer_sort` (func 238)
  - Flagship theorems:
    - `Proofs.InferAppBinder.chk_infer_app_pwp` (func 234)
    - `Proofs.InferAppBinder.chk_infer_binder_pwp` (func 240)
    - `Proofs.InferAppBinder.chk_infer_lam_pwp` (func 241)
    - `Proofs.InferAppBinder.chk_infer_forall_pwp` (func 242)
-/
