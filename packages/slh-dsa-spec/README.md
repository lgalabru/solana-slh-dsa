# slh-dsa-spec

The FIPS 205 verification algorithms in Lean, over bytes: the specification the on-chain program
is held to.

| Module | What |
|---|---|
| `SlhDsa.Params` | The SLH-DSA-SHA2-128s and SLH-DSA-SHA2-128f parameter sets and derived lengths |
| `SlhDsa.Spec` | `verify` (Algorithm 24), `verifyInternal` (Algorithm 20) and everything they use |
| `SlhDsaTest.Acvp` | Runs both against NIST's ACVP vectors (`lake exe slh-dsa-acvp`) |

[`source-notes/fips-205.md`](source-notes/fips-205.md) maps each definition to its section or
algorithm and records where the transcription differs from the pseudocode in form.

Imports: Lean core and `LeanSVM.Sha256` only, so the specification does not depend on the program.
