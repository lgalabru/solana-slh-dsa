# slh-dsa-proof

Proofs, checked by Lean's kernel, that the on-chain program (`SlhDsaProgram.Verifier`) computes
the FIPS 205 specification (`SlhDsa.Spec`). The design and what was learned are in
[RFD 0003](../../docs/rfd/0003-program-equals-specification.md); what the proof rests on is in
the program's [trust boundary](../slh-dsa-program/TRUST.md#what-the-proof-rests-on).

## The theorems

- **`SlhDsaProof.processVerify_spec`:** for a buffer the program accepts and well-formed
  instruction data, the `Verify` instruction succeeds exactly when `SlhDsa.verify SHA2_128s`
  accepts the public key, context, signature and message, and otherwise fails with
  `invalidSignature`.
- **`SlhDsaProof.verify_spec`:** the same for the verification itself, for any scratch region that
  is aligned and overlaps none of its inputs.

Both depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). A
`#guard_msgs` test fails the build otherwise, and `lake --wfail build` checks everything.

## Modules, bottom up

| Module | Proves |
|---|---|
| `Memory`, `Frame`, `Store` | Byte reads and writes; `Changes`, the frame every step is stated with; stores as `writeBytes` |
| `Bytes`, `Loads`, `Lists` | `toInt` windows, `base_2b` nibbles and 12-bit indices, big-endian loads, `chunks` of a read |
| `Hash`, `Steps` | `tweak1` and `tweak2` compute `thash` (`F`, `H`, `T_ℓ`); `copy16` |
| `Address` | Each address setter updates the compressed address as FIPS 205's Table 3 does |
| `Wots` | WOTS+ chains, digits, checksum and public key (Algorithms 5 and 8) |
| `Tree` | The Merkle climb, XMSS, the hypertree and FORS (Algorithms 11, 13 and 17) |
| `Message` | `H_msg` (Section 11.2.1) |
| `Verify` | `verify` and the `Verify` instruction (Algorithms 20 and 24) |
