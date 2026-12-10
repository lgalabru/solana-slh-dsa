# slh-dsa-proof

Proofs, checked by Lean's kernel, that the on-chain program (`SlhDsaProgram.Verifier`) computes
the FIPS 205 specification (`SlhDsa.Spec`). The plan, layer by layer, and its state are in
[RFD 0003](../../docs/rfd/0003-program-equals-specification.md).

| Module | Proves |
|---|---|
| `SlhDsaProof.Memory` | Byte-level facts about lean-svm's memory: splitting `readBytes`, word copies, what a write leaves alone |
| `SlhDsaProof.Hash` | `tweak1_spec`: `tweak1` writes `thash` (FIPS 205's `F` and `T_ℓ`) of its input, keeps the hash prefix, and changes only the bytes it names |

Every theorem depends only on Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`); `#guard_msgs` tests fail the build otherwise. `lake --wfail build` checks them all.
