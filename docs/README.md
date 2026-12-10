# Documentation

| Read | For |
|---|---|
| [ADR 0001: On-chain SLH-DSA verifier](adr/0001-onchain-verifier.md) | What the program verifies, how signatures reach it, its cost and how it is checked |
| [RFD 0001: Pre-hash interface and further parameter sets](rfd/0001-prehash-and-parameter-sets.md) | Open: extending beyond SHA2-128s, pure |
| [RFD 0002: lean-svm as an Anchor replacement](rfd/0002-lean-svm-anchor-gaps.md) | Open: framework gaps found while building this program |
| [RFD 0003: Proving the program computes the specification](rfd/0003-program-equals-specification.md) | Adopted: how the equivalence proof is built, and what it taught |

Package-level references live with their code: the [FIPS 205 source notes](../packages/slh-dsa-spec/source-notes/fips-205.md)
and the program's [trust boundary](../packages/slh-dsa-program/TRUST.md).
