import Lake
open Lake DSL

/-!
## solana-slh-dsa

SLH-DSA (FIPS 205) signature verification on Solana. One package, one build directory; each
library's sources live under `packages/`:

* `slh-dsa-spec`: the FIPS 205 verification algorithms over bytes, and their ACVP tests.
* `slh-dsa-program`: the on-chain program, compiled to sBPF by lean-svm.
* `slh-dsa-proof`: proofs that the program computes the specification.

lean-svm is the `lgalabru` fork, checked out next to this repository during development.
-/

package «solana-slh-dsa» where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
  testDriver := "slh-dsa-acvp"

require «lean-svm» from "../lgalabru"

@[default_target]
lean_lib SlhDsa where
  srcDir := "packages/slh-dsa-spec"
  roots := #[`SlhDsa]
  globs := #[.andSubmodules `SlhDsa]

lean_lib SlhDsaTest where
  srcDir := "packages/slh-dsa-spec"
  roots := #[`SlhDsaTest]
  globs := #[.andSubmodules `SlhDsaTest]

@[default_target]
lean_lib SlhDsaProgram where
  srcDir := "packages/slh-dsa-program"
  roots := #[`SlhDsaProgram]
  globs := #[.andSubmodules `SlhDsaProgram]

@[default_target]
lean_lib SlhDsaProof where
  srcDir := "packages/slh-dsa-proof"
  roots := #[`SlhDsaProof]
  globs := #[.andSubmodules `SlhDsaProof]

/-- Runs the specification against NIST's ACVP vectors: `lake exe slh-dsa-acvp [vectors.json]`. -/
@[default_target]
lean_exe «slh-dsa-acvp» where
  srcDir := "packages/slh-dsa-spec"
  root := `SlhDsaTest.Acvp
