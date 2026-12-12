import Proofs.E4InductQuot.QuotSound
import Proofs.E4InductQuot.ProjSound
import Proofs.E4InductQuot.InductSound

/-!
  `Proofs.E4InductQuot` — Wave 23 Track 4 (`E4`) Real Wasm32 Bytecode Soundness
  for Quotients (`$add_quot`, `$chk_insert_quot_decl`, `$chk_aux1`, `$chk_mk_pi`, `$chk_mk_app2`),
  Projections (`$chk_is_prop_type`, `$chk_infer_proj` Prop-elimination & `HasType.proj`),
  and Inductives (`$chk_validate_type_decl`, `$chk_find_ind_idx`, `$chk_occurs_any_ind`,
  `$chk_is_pos_arg_mutual`, and `Spec.ValidInductStrict`).
-/

namespace Proofs.E4InductQuot

open Wasm Kernel Spec Generated.All Generated.Vertical

/-- Mechanical SHA-256 binding check: all `E4` bytecode proofs target the exact same
    compiled `build/lean_kernel_wasi.wasm` binary (`WASM_SHA256`). -/
theorem e4_sha256_lock :
    Generated.All.WASM_SHA256 = Generated.Vertical.WASM_SHA256 := rfl

end Proofs.E4InductQuot
