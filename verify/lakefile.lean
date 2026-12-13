import Lake
open Lake DSL

package verify where
  -- Zero external dependencies (no Mathlib) for fast, minimal-TCB builds.

@[default_target]
lean_lib Verify where
  roots := #[`Verify]

lean_lib Wasm where
  globs := #[.submodules `Wasm]

lean_lib Generated where
  globs := #[.submodules `Generated]

lean_lib GeneratedVerify where
  globs := #[.submodules `GeneratedVerify]

lean_lib Kernel where
  roots := #[`Kernel]

lean_lib Spec where
  globs := #[.submodules `Spec]

lean_lib VerticalSoundness where
  roots := #[`VerticalSoundness]

lean_lib VerticalSoundnessF2 where
  roots := #[`VerticalSoundnessF2]

lean_lib VerticalSoundnessF3 where
  roots := #[`VerticalSoundnessF3]

lean_lib Proofs where
  globs := #[.submodules `Proofs]

lean_lib WasmToX86 where
  globs := #[.andSubmodules `WasmToX86]
