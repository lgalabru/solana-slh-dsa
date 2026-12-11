# ADR 0001: On-chain SLH-DSA verifier

Status: accepted · Living design
Updated: 2026-12-11

## Scope and concepts

A Solana program, written in Lean and compiled to sBPF with lean-svm, that verifies SLH-DSA
signatures as FIPS 205 specifies them. SLH-DSA is NIST's stateless hash-based signature standard:
its security rests only on the hash function, which makes it a conservative post-quantum choice.

| SLH-DSA-SHA2-128s | |
|---|---|
| Public key | 32 B (`PK.seed` ‖ `PK.root`) |
| Signature | 7,856 B |
| Message | any length, with a context string of up to 255 B |
| Hash | SHA-256 only (FIPS 205, Section 11.2.1) |
| Structure | FORS `k = 14, a = 12` under a hypertree of `d = 7` XMSS layers of height 9; WOTS+ `w = 16` |

## Current design and rationale

**Why SHA2-128s.** It has the smallest signature of the SHA2 sets, and its hashes are all SHA-256,
which Solana provides as the `sol_sha256` syscall. The SHAKE sets would need SHA-3 written in software, and
the categories 3 and 5 sets need SHA-512; neither is a syscall. The `f` ("fast") sets trade larger
signatures (17,088 B for SHA2-128f) for faster signing, which an on-chain verifier gains nothing from.

**Specification first.** [`SlhDsa.Spec`](../../packages/slh-dsa-spec/SlhDsa/Spec.lean) restates the
FIPS 205 verification algorithms over bytes, one definition per algorithm
([source notes](../../packages/slh-dsa-spec/source-notes/fips-205.md)). It hashes with
`LeanSVM.Sha256.hash`, the function lean-svm uses to model `sol_sha256`, so the program can be
proved against it with one hash definition. It is checked against NIST's ACVP vectors.

**Pure interface only.** The program exposes `slh_verify` (Algorithm 24), the interface FIPS 205
gives applications. It takes the context string and frames the message itself. The internal
function (Algorithm 20) is tested through the specification but not exposed.

**Transport.** A signature and its message do not fit in a transaction, even a v1 transaction
(SIMD-0385, 4,096 B). The client writes both into a program-owned buffer account in chunks, then
calls `Verify`, which reads them there. The vectors runbook uses v1 transactions: a 7,856-byte
signature and its message take three or four transactions instead of a dozen legacy ones. `Verify` succeeds or fails the instruction, so a later instruction in the same transaction,
or a program calling it, can rely on the outcome. `Close` then returns the buffer's rent. The
buffer logic is lean-svm's `LeanSVM.UploadBuffer`, not code of this program. Instructions and the
buffer layout are in the [program README](../../packages/slh-dsa-program/README.md).

**Program shape.**
- **Hash prefix in scratch.** Every tweakable hash starts with `PK.seed ‖ toByte(0, 48) ‖ ADRSc`.
  The program keeps those 86 bytes in scratch memory, with the compressed address inside them, and
  updates the address in place with functions named after FIPS 205's member functions (Table 3).
  `F`, `H` and `T` are then one `sol_sha256` call over two or three slices, with no copying.
- **Small inner calls.** The loops only touch the words that change: the hash address in a chain,
  the height and index in a climb. Their calls stay within the five arguments sBPF passes in
  registers.
- **Shared scratch region.** All scratch memory (920 bytes) is one region at the start of the
  program heap, passed down. It was a stack allocation until lean-svm's stack-escape check
  (lean-svm#48) began refusing stack pointers that helpers reach through memory, as the
  `sol_sha256` slice descriptors do; a heap pointer is a plain address. Its fields are declared
  with `svm_scratch`, which computes their aligned offsets.
- **SDK for the plumbing.** Byte helpers, multi-slice hashing (`Slices`), custom errors
  (`svm_errors`), the scratch layout and the upload buffer come from `LeanSVM.Sdk`
  ([lgalabru/lean-svm#2](https://github.com/lgalabru/lean-svm/pull/2)), so `Verifier.lean` holds
  the FIPS 205 algorithms and the `Verify` instruction.

## Compute budget

Measured on a Surfpool surfnet (Agave 4.3.2 runtime) and on devnet for the certified build
(8,856 B) that the deployment runbook ships, sent as v1 transactions whose config carries the
compute unit limit: 404,160 and 415,656 CU on the two valid NIST vectors. The stack-scratch
build before it (8,784 B, the lean-svm of 2026-12-10) measured 404,188 and 415,684. Before the
SDK port (8,400 B, no `Close`),
the same vectors cost 404,170 and 415,666 CU: dispatching on an argument slice costs 18 CU. Sent as legacy transactions, the
compute-budget instruction added 120 CU (404,290 and 415,786); the default build (8,264 B)
measured 403,776 and 415,272 CU that way.

Cost varies with the signature: a WOTS+ chain runs from its digit to `w − 1`, and the digits come
from the digest. A verification makes about 2,100 SHA-256 calls on average; each `F` costs about
140 CU in the syscall. The worst case is estimated near 700,000 CU (not measured). Uploading a
signature and a 1 KB message takes three v1 `Write` transactions (3,500 bytes with the account
creation, then up to 3,800).

## Implementation map

| Path | Role |
|---|---|
| `packages/slh-dsa-spec/SlhDsa/Params.lean` | Parameter sets (Table 2), derived lengths (equations 5.1 to 5.4) |
| `packages/slh-dsa-spec/SlhDsa/Spec.lean` | FIPS 205 verification over bytes |
| `packages/slh-dsa-spec/SlhDsaTest/Acvp.lean` | Specification against NIST's vectors |
| `packages/slh-dsa-program/SlhDsaProgram/Verifier.lean` | The on-chain program (`Write`, `Verify`, `Close`) |
| `scripts/acvp/extract.py` | Selects the implemented vectors from NIST's file |
| `runbooks/deployment/` | Surfpool runbook: deploys the certified build from `build/` |
| `scripts/acvp/runbook.py` | Generates the Surfpool `vectors` runbook from NIST's vectors |
| `scripts/acvp/check.py` | Checks each `Verify` on the surfnet against NIST's verdict |
| `Justfile` | Build, test and vector recipes |

## Verification

`just test` runs all of the following:

- **Specification:** `SlhDsa.verify` and `SlhDsa.verifyInternal` agree with NIST on all 56 ACVP
  vectors for SHA2-128s and SHA2-128f, pure and internal (8 valid, 48 invalid: wrong signature
  length, modified `R`, FORS or hypertree signature, modified message).
- **Program:** on a surfnet, the deployment runbook deploys the certified build and the vectors
  runbook sends every SHA2-128s pure vector as v1 transactions: `CreateAccountWithSeed` and the
  first `Write`, the remaining `Write`s, then `Verify`, and finally `Close` (85 transactions). `check.py` requires success for the 2
  valid vectors and error `1` for the 12 invalid ones. Two more writes must be refused: one past
  the end of a buffer (error `2`) and one by a key that is not its authority (error `3`), and
  every buffer must close.
- **Compiler:** the deployed build passes lean-svm's certification (lowering, 251 optimizer
  steps, register allocation and code generation).
- **In the kernel:** every size the program uses is tied to `SHA2_128s` by `svm_const`; the
  derived lengths of both parameter sets are pinned to FIPS 205's table.
- **Equivalence, in the kernel:** `SlhDsaProof.processVerify_spec` proves that `Verify`
  succeeds exactly when `SlhDsa.verify SHA2_128s` accepts, for every input, against lean-svm's
  model of memory and `sol_sha256`. The proof is built bottom up: memory and stores, the
  tweakable hashes, the address setters, the WOTS+ chains and digits, the Merkle climb, XMSS,
  the hypertree, FORS, `H_msg`, then `verify` and the instruction. Each layer states the bytes it
  writes and a frame for everything else, so the layers compose. A `#guard_msgs` test fails the
  build if either theorem depends on any axiom beyond `propext`, `Classical.choice` and
  `Quot.sound`. The design and what was learned are in
  [RFD 0003](../rfd/0003-program-equals-specification.md).

`just vectors` re-fetches NIST's file at the pinned commit, checks its SHA-256, and regenerates
the vectors.

## Trade-offs and gaps

- **The proof is relative to lean-svm's model** of memory and `sol_sha256`, and lean-svm's
  front end from Lean to its IR is trusted ([trust boundary](../../packages/slh-dsa-program/TRUST.md)).
  The buffer and instruction-data checks before verification are hypotheses of the theorem,
  not part of it.
- **One parameter set on chain**, and no pre-hash interface ([RFD 0001](../rfd/0001-prehash-and-parameter-sets.md)).
- **Per-instruction accounts are parsed by hand** in the entrypoint; lean-svm's `svm_accounts`
  assumes one account list per program ([RFD 0002](../rfd/0002-lean-svm-anchor-gaps.md)).
