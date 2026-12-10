# RFD 0001: Pre-hash interface and further parameter sets

State: idea
Authors: Ludo Galabru · Started: 2026-12-10

## Problem

The program implements SLH-DSA-SHA2-128s with the pure interface (FIPS 205, Algorithm 24). Two
extensions may be needed:

- **Pre-hash** (`hash_slh_verify`, Algorithm 25): the signer signs a digest of the message, so
  the verifier only needs the digest. On chain, that would drop the message upload entirely.
- **Other parameter sets:** higher security categories (SHA2-192s, SHA2-256s) or the SHAKE sets,
  for signers that only produce those.

## Sketch

- **Pre-hash with SHA-256:** frame `M' = 1 ‖ |ctx| ‖ ctx ‖ OID(SHA-256) ‖ SHA-256(M)` and reuse
  the existing verifier. SHA-256 is a syscall, so this adds one small hash.
- **Other sets:** make the program generic over `SlhDsa.Params` the way the specification already
  is, and instantiate it per set.

## Open questions

- **Which pre-hash functions?** NIST's vectors use 12 (SHA-2, SHA-3, SHAKE). Only SHA-256 is cheap
  on chain. Resolved by asking which ones signers will use.
- **Categories 3 and 5 cost.** They need SHA-512, which is not a syscall. Resolved by measuring a
  SHA-512 written in Lean, compiled to sBPF.
- **SHAKE sets cost.** Same question for SHA-3 written in software, compared with the syscall-backed SHA2 sets.

## Risks

Each parameter set multiplies the vectors to run and, later, the proofs to maintain.

## What we learned

- 2026-12-10: NIST's ACVP vectors cover every parameter set, interface and pre-hash function, so
  each extension comes with official vectors (`scripts/acvp/extract.py` selects them).
