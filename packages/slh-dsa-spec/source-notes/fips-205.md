# FIPS 205 source correspondence

The reference is **FIPS 205, Stateless Hash-Based Digital Signature Standard** (NIST, August
2024), <https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf>, SHA-256 of the PDF
`8ef34228276f3386d23cb0da8c14592b8cfb0db3358016bba64df7a004f8d13d`. Reviewed 10 December 2026.

## Scope

`SlhDsa.Spec` restates the **verification** algorithms only, for the SHA2 parameter sets of
security category 1: SLH-DSA-SHA2-128s and SLH-DSA-SHA2-128f. Key generation, signing and the
pre-hash interface (`hash_slh_verify`, Algorithm 25) are out of scope. So are the SHAKE sets and
the SHA2 sets of categories 3 and 5, which need SHAKE256 or SHA-512.

The conformance evidence is NIST's ACVP vectors (`scripts/acvp/vectors/SOURCE`): 56 of 56 agree, across both
parameter sets and both the pure and internal interfaces.

## Definition by definition

| `SlhDsa` | FIPS 205 | Notes |
|---|---|---|
| `Params`, `SHA2_128s`, `SHA2_128f` | Section 11, Table 2 | Derived lengths pinned by `decide` |
| `Params.w`, `len1`, `len2`, `len` | Equations 5.1 to 5.4 | `len2` is the closed form Algorithm 1 computes |
| `toInt`, `toByte` | Algorithms 2 and 3 | — |
| `base2b` | Algorithm 4 | Closed form; see below |
| `Adrs`, `Adrs.setTypeAndClear` | Section 4.2, Tables 1 and 3 | One field per address word |
| `Adrs.compress` | Section 11.2, Figure 18 | `ADRS[3] ‖ ADRS[8:16] ‖ ADRS[19] ‖ ADRS[20:32]` |
| `thash` | Section 11.2.1 | `F`, `H` and `T_ℓ` are the same function for category 1 |
| `hMsg`, `mgf1` | Section 11.2.1; RFC 8017, B.2.1 | — |
| `chain` | Algorithm 5 | — |
| `wotsDigits`, `wotsPkFromSig` | Algorithm 8 | Lines 1 to 7 are `wotsDigits` |
| `xmssPkFromSig`, `climb`, `climbStep` | Algorithm 11 | Lines 6 to 16 are `climb` |
| `htVerify`, `htLayer` | Algorithm 13 | — |
| `forsPkFromSig` | Algorithm 17 | Lines 6 to 18 use `climb` |
| `verifyInternal` | Algorithm 20 | Also refuses a public key of the wrong length |
| `verify` | Algorithm 24 | — |

## Departures in form

Each is a restatement, not a change of behavior. The ACVP vectors exercise all of them.

- **Addresses by field.** FIPS 205 keeps `ADRS` as 32 bytes and updates it with member functions.
  `Adrs` keeps the fields and serializes them only when hashing (`compress`). The member functions
  become record updates.
- **Mutation becomes threading.** The pseudocode passes `ADRS` by reference and mutates it. Here
  each function returns or receives the address it needs. In Algorithm 13, the address that
  `xmss_pkFromSig` leaves behind is never read before `setTypeAndClear` resets it, so a fresh
  address per layer is equivalent.
- **`base_2b` in closed form.** Algorithm 4 consumes bytes into an accumulator. `base2b` reads the
  `b`-bit fields of `toInt X`, most significant first. The two agree whenever
  `out_len · b ≤ 8 |X|`, which holds at every call: `md` (168 bits for 128s, 198 of 200 for 128f),
  a WOTS+ message (128 bits) and the checksum (12 of 16 bits).
- **Tree index halving.** The climbs halve the tree index with `⌊i / 2⌋`. The pseudocode writes
  `getTreeIndex()/2` on even steps and `(getTreeIndex() − 1)/2` on odd ones; both are `⌊i / 2⌋`.

## Conditions

- Byte strings are Lean lists; lengths are unbounded. The on-chain program bounds them
  (`packages/slh-dsa-program/TRUST.md`).
- SHA-256 is `LeanSVM.Sha256.hash`, lean-svm's model of `sol_sha256`. Its own tests are in
  lean-svm; this project checks it only through the ACVP vectors.
