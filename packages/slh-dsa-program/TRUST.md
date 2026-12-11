# Trust boundary

What a successful `Verify` means, and what it rests on.

## What is checked

- **Against NIST.** The certified build (`--certify`), deployed on a Surfpool surfnet, agrees
  with NIST's verdict on all 14 SLH-DSA-SHA2-128s ACVP vectors of the pure interface: 2 valid
  signatures accepted, 12 invalid ones refused with error `1`. Buffers are created with a real
  `CreateAccountWithSeed` and filled with real `Write` transactions.
- **Against the specification.** `SlhDsa.Spec` agrees with NIST on all 56 vectors of both
  128-bit SHA2 sets and both interfaces.
- **By the compiler.** `--certify` checks that lowering, the optimizer (251 steps) and register
  allocation and code generation preserve the Lean program's behavior.
- **In the kernel.** Every size the program uses is a literal tied to `SlhDsa.SHA2_128s` by a
  theorem `svm_const` generates (`NAME.toNat_eq`).
- **The program computes the specification, in the kernel.** `SlhDsaProof.processVerify_spec`
  ([`slh-dsa-proof`](../slh-dsa-proof/README.md)): for a buffer the program accepts and
  well-formed instruction data, `Verify` succeeds exactly when `SlhDsa.verify SHA2_128s` accepts
  the public key, context, signature and message it reads, and otherwise fails with
  `invalidSignature`. It covers every input, not 14 vectors, and depends only on Lean's standard
  axioms. `SlhDsaProof.verify_spec` is the same statement for the verification itself.

## What the proof rests on

The chain from FIPS 205 to the deployed bytes has three links; the middle one is trusted.

1. **FIPS 205 to `SlhDsa.Spec`:** a line-by-line transcription, checked against NIST's 56 ACVP
   vectors ([source notes](../slh-dsa-spec/source-notes/fips-205.md)). A reviewer reads it.
2. **`SlhDsa.Spec` to the Lean program:** proved (above), against lean-svm's model of the
   machine:
   - **Memory** is a byte map, and loads and stores read and write it as `SvmState` says.
   - **`sol_sha256`** computes `LeanSVM.Sha256.hash` of the ranges its descriptors name
     (`sysSha256_spec`). That function is itself checked against NIST's SHA-256 vectors, not
     proved equal to the syscall.
3. **The Lean program to sBPF:** lean-svm's `--certify` checks lowering, optimization, register
   allocation and code generation. **The front end, from Lean to lean-svm's IR, is trusted.**

The proof also takes as given what lies outside `processVerify`:
- **The buffer check:** `UploadBuffer.payload` accepted the buffer.
- **The instruction data:** it is well formed (`PK`, the context length and context, the two
  lengths), and the signature and message fit in the payload.
- **The memory map:** the scratch, at the start of the program heap, does not overlap the
  instruction data or the buffer. That holds in Solana's memory map, where the heap, the input
  region and account data are separate regions. lean-svm's model does not bound the heap: the
  proof assumes the scratch's 920 bytes exist, which they do (Solana maps 32 KiB).

## Assumptions

- The runtime matches lean-svm's model: tested on a Surfpool surfnet and on devnet, not proved.
- The buffer's creator writes to it in the transaction that creates it (see the README).

## Limits

- **Context:** at most 255 bytes, as FIPS 205 requires; the length is one byte.
- **Signature length:** read as `u16`; anything but 7,856 is refused as invalid.
- **Message length:** read as `u32`; the message must fit in the buffer, so in practice it is
  bounded by the 10 MiB account limit. Hashing costs about one CU per two bytes.
- **Compute:** 404,160 and 415,656 CU on the two valid vectors. Cost varies with the
  signature, since WOTS+ chain lengths depend on the digest. In the worst case each of the 7
  layers hashes 510 chain steps instead of about 262 on average, which puts the estimate near
  700,000 CU (not measured), within the 1.4 million per-transaction limit.
