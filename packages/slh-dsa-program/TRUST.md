# Trust boundary

What a successful `Verify` means, and what it rests on.

## What is checked

- **Against NIST.** The certified build (`--certify`), deployed on a Surfpool surfnet, agrees
  with NIST's verdict on all 14 SLH-DSA-SHA2-128s ACVP vectors of the pure interface: 2 valid
  signatures accepted, 12 invalid ones refused with error `1`. Buffers are created with a real
  `CreateAccountWithSeed` and filled with real `Write` transactions.
- **Against the specification.** `SlhDsa.Spec` agrees with NIST on all 56 vectors of both
  128-bit SHA2 sets and both interfaces.
- **By the compiler.** `--certify` checks that lowering, the optimizer (213 steps) and register
  allocation and code generation preserve the Lean program's behavior.
- **In the kernel.** Every size the program uses is a literal tied to `SlhDsa.SHA2_128s` by a
  theorem `svm_const` generates (`NAME.toNat_eq`).

## What is not yet proved

- **The program computes `SlhDsa.verify`.** There is no complete proof yet. Agreement rests on
  the 14 on-chain vectors, only 2 of them valid. The proof is under way in
  [`slh-dsa-proof`](../slh-dsa-proof/README.md): so far, that `tweak1` computes FIPS 205's `F`. The compiler certificates cover the compiler, not the
  program's logic.
- **The Lean front end.** lean-svm's first step, from Lean to its IR, is trusted.
- **The runtime.** A Surfpool surfnet (Surfpool 1.6.1, Agave 4.3.2 runtime) stands in for the
  validator; the program has not run on a cluster.

## Assumptions

- `sol_sha256` computes SHA-256 as lean-svm models it (`LeanSVM.Sha256.hash`).
- The buffer's creator writes to it in the transaction that creates it (see the README).

## Limits

- **Context:** at most 255 bytes, as FIPS 205 requires; the length is one byte.
- **Signature length:** read as `u16`; anything but 7,856 is refused as invalid.
- **Message length:** read as `u32`; the message must fit in the buffer, so in practice it is
  bounded by the 10 MiB account limit. Hashing costs about one CU per two bytes.
- **Compute:** 404,290 and 415,786 CU on the two valid vectors. Cost varies with the
  signature, since WOTS+ chain lengths depend on the digest. In the worst case each of the 7
  layers hashes 510 chain steps instead of about 262 on average, which puts the estimate near
  700,000 CU (not measured), within the 1.4 million per-transaction limit.
