<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/banner-light.svg">
    <img alt="solana-slh-dsa: post-quantum signatures, verified on Solana" width="100%" src="docs/assets/banner-light.svg">
  </picture>
</div>

**solana-slh-dsa is an experiment in verifying post-quantum signatures on
Solana.** It is an SLH-DSA
([FIPS 205](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf))
verifier written in Lean 4, compiled to sBPF with
[lean-svm](https://github.com/lgalabru/lean-svm), and checked transaction by
transaction against NIST's official test vectors.

New to SLH-DSA? [How SLH-DSA works](https://lgalabru.github.io/solana-slh-dsa/) is an interactive guide that
explains the scheme from scratch and quizzes you along the way.

> [!IMPORTANT]
> This repository is purely experimental: a study of what Lean and lean-svm can
> do, not a product. Do not use it, deploy it to mainnet, or build on it. It has
> not been audited. The proof that the program computes the specification rests
> on lean-svm's model of the Solana runtime and on its trusted front end. Its
> interfaces will change without notice, and it is provided "as is", without
> warranties of any kind. See [what is and is not established](packages/slh-dsa-program/TRUST.md).

> [!TIP]
> Its sibling, [solana-ml-dsa](https://github.com/lgalabru/solana-ml-dsa), verifies the lattice-based standard, ML-DSA (FIPS 204), the same way: a Lean specification, a program compiled with lean-svm, NIST's vectors on devnet, and a proof that the program computes the specification.

| | |
| --- | --- |
| **Specification** | FIPS 205 verification in Lean: 56 of 56 NIST ACVP vectors agree (SHA2-128s and SHA2-128f, pure and internal interfaces) |
| **Program** | SLH-DSA-SHA2-128s, pure interface: 14 of 14 NIST vectors agree on chain, about 410,000 compute units per verification, 8.8 KB certified build |
| **Compilation** | lean-svm's `--certify` passes; the certified build is the one deployed |
| **Proof of equivalence** | Proved in the kernel: the `Verify` instruction succeeds exactly when `SlhDsa.verify` accepts, for every input ([`slh-dsa-proof`](packages/slh-dsa-proof/README.md), [what it rests on](packages/slh-dsa-program/TRUST.md#what-the-proof-rests-on)) |

## Run it

You need [elan](https://github.com/leanprover/elan) (Lean),
[Surfpool](https://surfpool.run), the
[Solana CLI](https://solana.com/docs/intro/installation), Python 3,
[just](https://just.systems), and the lean-svm fork cloned next to this
repository:

```sh
git clone -b feat/sdk-glue https://github.com/lgalabru/lean-svm ../lgalabru
```

The vectors travel in v1 transactions
([SIMD-0385](https://github.com/solana-foundation/solana-improvement-documents/pull/385),
up to 4,096 bytes). Surfpool's runbooks gain v1 support with
[solana-foundation/txtx#435](https://github.com/solana-foundation/txtx/pull/435);
until a Surfpool release includes it, build Surfpool against that branch (uncomment
the local `txtx-*` patches in Surfpool's `Cargo.toml`) and point `SURFPOOL` at the
binary:

```sh
export SURFPOOL=/path/to/surfpool/target/release/surfpool
```

### 1. The specification against NIST's vectors

```sh
just test-spec
```

This builds every library with warnings as errors, then runs
`SlhDsa.verify` on all 56 vectors in
[`scripts/acvp/vectors/`](scripts/acvp/vectors/SOURCE): both parameter sets,
both interfaces, valid and invalid signatures.

### 2. The program on a local surfnet

```sh
just test
```

`just test` runs the specification, then compiles the program and sends it
every vector. If no surfnet is listening on port 8899 it starts one for the
run. To watch the transactions land in Surfpool's dashboard, start one
yourself first, in another terminal:

```sh
just surfnet    # terminal 1: a local surfnet, offline
just test       # terminal 2
```

Step by step, `just test` does this:

| Step | Command | What happens |
| --- | --- | --- |
| Build | `just program` | Compiles `SlhDsaProgram` to `build/slh_dsa.so` and the certified `build/slh_dsa.cert.so`, and creates throwaway keys in `build/` (program, payer, intruder). It never touches `~/.config/solana/id.json`. |
| Deploy | `just deploy` | [`runbooks/deployment`](runbooks/README.md) funds the payer with a surfnet cheatcode, then deploys `build/slh_dsa.cert.so`. |
| Generate | `just runbooks` | Turns NIST's SHA2-128s vectors into [`runbooks/vectors`](runbooks/README.md): 71 v1 transactions that create a buffer for each vector, write its signature and message in chunks of up to 3,800 bytes, then verify it. |
| Send | `surfpool run vectors` | Sends them. Invalid vectors fail on chain, which is the point: `Verify` runs without preflight so each rejection lands as a transaction that can be checked. |
| Check | `scripts/acvp/check.py` | Fetches every `Verify` transaction and compares it with NIST's verdict, and checks that the buffers refuse two illegal writes. It exits non-zero on any disagreement. |

Surfpool's log prints a `custom program error: 0x1` for each of the 12
invalid vectors. That is the program rejecting them, as NIST expects;
`check.py` is the verdict.

### 3. The program on devnet

The devnet RPC faucet is closed, so the throwaway payer needs devnet SOL from
you: about 1.4 SOL while it runs, mostly rent for the 14 buffers. The runbook closes
every buffer at the end, so all but the deployment (about 0.12 SOL) and the fees
comes back.

```sh
just fund-devnet    # prints the payer's address and balance; send SOL there, e.g. from faucet.solana.com
just test-devnet    # deploys, sends every vector, checks them, and updates the table below
```

devnet's public RPC is rate limited and load balanced, which can fail a run with
"Blockhash not found". To use a provider's devnet endpoint instead, set
`DEVNET_RPC_URL`; it goes into a local manifest that Git ignores.

## Results

Each row is one of NIST's SLH-DSA-SHA2-128s ACVP vectors (pure interface),
followed by the two writes the buffer must refuse. **NIST expects** is NIST's
verdict; **On chain** is what the deployed program did, linked to its
transaction. `just test-devnet` rewrites this table, and only when every row
agrees.

<!-- acvp:results begin: generated by scripts/acvp/check.py --readme -->
Program [`FZmae3vfzBdmYxymgStmhU8LvswumJcvPK6K4ciEW6L1`](https://explorer.solana.com/address/FZmae3vfzBdmYxymgStmhU8LvswumJcvPK6K4ciEW6L1?cluster=devnet) on devnet.

| tcId | NIST case | NIST expects | On chain | Compute units |
| ---: | --- | :---: | :---: | ---: |
| [253](scripts/acvp/vectors/slh-dsa-sigver.json#L311) | invalid signature - too small | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/5GoNNNJ8RcBXCxCvZDLF4gw4NUD8HKtBCBXNhJ8nDjZWZ5cEzg6k8mRbAALCHQ6Ch4fmqsAEmoq1oQ4UEh5ZLaQz?cluster=devnet) | — |
| [254](scripts/acvp/vectors/slh-dsa-sigver.json#L322) | modified signature - SIGHT | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/4TdbpoTYZkkoe9k2oo7KWzU9q461WUtmfB8TXFD9ACf4UsXvjQu4rXLRvZhkavNAaWbK8hAzNXnGGe9YR1PiwPF4?cluster=devnet) | — |
| [255](scripts/acvp/vectors/slh-dsa-sigver.json#L333) | modified signature - R | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/3WChh69qGoj1bKveTyFzPfr83Xbki2D4JzH91yxyBkD23WShiyXfkMGLgk1iEDJ53F5PVKGcrnQEDkuTA1nUtUTK?cluster=devnet) | — |
| [256](scripts/acvp/vectors/slh-dsa-sigver.json#L344) | modified message | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/DKR3QC9zdX3CfgadGPEgwZXLvYzzvh3mRfvSWnftfRNJVRcgdrmCu1LHdQ1Ce9wUxpeMMgMMnHVavGwMqoQtMmP?cluster=devnet) | — |
| [257](scripts/acvp/vectors/slh-dsa-sigver.json#L355) | invalid signature - too small | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/2oUHaEcsbs6YikhBCjrfdnPm2VrRAoZ9u8hWjYZiKS1r6nUnPXz6CgfpuNLLcfNCW6DheMNfhdU691w36nNEaXkx?cluster=devnet) | — |
| [258](scripts/acvp/vectors/slh-dsa-sigver.json#L366) | valid signature and message - signature should verify successfully | ✅ valid | [🟢 verified](https://explorer.solana.com/tx/Lr444Q3gWBuXmnnYpc1BHaCp3TNjJrm7BR7hFNWAeu3h7EQFuzkkGbqzG3tGdxQoeZ7VxNpyBkiMocrVfRbVffK?cluster=devnet) | [404,160](https://explorer.solana.com/tx/Lr444Q3gWBuXmnnYpc1BHaCp3TNjJrm7BR7hFNWAeu3h7EQFuzkkGbqzG3tGdxQoeZ7VxNpyBkiMocrVfRbVffK?cluster=devnet) |
| [259](scripts/acvp/vectors/slh-dsa-sigver.json#L377) | modified signature - SIGFORS | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/34GkAp74iiym9QTa4YBU7yS1neThbftD2yywv6HP8vjiVTNQxcnezMoTFAvY9G7Nj7FbbGgke1STzC9Qi6RwzX4a?cluster=devnet) | — |
| [260](scripts/acvp/vectors/slh-dsa-sigver.json#L388) | invalid signature - too large | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/38Z26pzA8tzS1AKeizVVqjnmjuAh4A4dWRuP7iZMweWYgcjhkXqApYQgDiNATnucnHcq2B3wVg7m6GVHG4KZRYsS?cluster=devnet) | — |
| [261](scripts/acvp/vectors/slh-dsa-sigver.json#L399) | modified message | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/2NyYAwnvEiXgyKDBg7omtFEQhUnRqwk2dTAXXbeNnMNeRyXJ1xkAuFsCLc8cVYQ8EgPVsizzZfogUmQyBvhAhK7Q?cluster=devnet) | — |
| [262](scripts/acvp/vectors/slh-dsa-sigver.json#L410) | modified signature - R | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/49aDBH7w5G5SukynkBcRitQPb2wHLxCcz4u9YzSftU8ViT8wRiuSaGu5TgpJKAZ6TaTjjCG4D5PjBAXv6jehm55B?cluster=devnet) | — |
| [263](scripts/acvp/vectors/slh-dsa-sigver.json#L421) | valid signature and message - signature should verify successfully | ✅ valid | [🟢 verified](https://explorer.solana.com/tx/46FoF9f6ySg95x9C4Z53FaGs5QT4eH8HPcCEK1ArftXMzck4fnCdDaf1X88PwDeSMY1TPUL38yNmuU8qP5q53YK1?cluster=devnet) | [415,656](https://explorer.solana.com/tx/46FoF9f6ySg95x9C4Z53FaGs5QT4eH8HPcCEK1ArftXMzck4fnCdDaf1X88PwDeSMY1TPUL38yNmuU8qP5q53YK1?cluster=devnet) |
| [264](scripts/acvp/vectors/slh-dsa-sigver.json#L432) | invalid signature - too large | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/3hcyysRVYYSmuPSZHPvn7q1UgZ6xb1eac2KRuf8ad6D2iQTy4sJ4GdH9bMeQPE1ZyUW5DRuwG2XCUjLwH7QTKsMe?cluster=devnet) | — |
| [265](scripts/acvp/vectors/slh-dsa-sigver.json#L443) | modified signature - SIGHT | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/4mGX5MrxCq4S1ZFrdxXTre4g3S2EGgde4ShNAvSbBCeQbMTNJqfP5LLtrQS2UH2Mu9tZwe8qTyaNpQzsWQTCSxhb?cluster=devnet) | — |
| [266](scripts/acvp/vectors/slh-dsa-sigver.json#L454) | modified signature - SIGFORS | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/2tnMS27nHr9MsRnq4h4KfvhYLjmHwAB8cY5oTgDvv6z6KSRkXJcToB3js19LYHPR4GXVGHvzGgLTGL1je5yapTb?cluster=devnet) | — |
| — | A write past the end of the buffer | ❌ refused | [🔴 refused](https://explorer.solana.com/tx/3z2yzVvUxw1norLSfNHyW7zktASZC1zMPPq4hRrv6wqPDXr6mU8xB9uvzzcQFkvvTmeEswRBe3JVkqxzyyqPXtX2?cluster=devnet) | — |
| — | A write by a key that is not the buffer's authority | ❌ refused | [🔴 refused](https://explorer.solana.com/tx/5cmNJRVq48UQh6vnsBSEQDmj9k9RXA3uGkzSfWxvNkSwexbBwG2ZEcFyjsCUN8niSAe3e348n6UuRZ79Dx4KMmqM?cluster=devnet) | — |
<!-- acvp:results end -->

## How it works

SLH-DSA signatures are large: 7,856 bytes for SHA2-128s, nearly twice what even a
v1 transaction (4,096 bytes) can carry. So the signature and the message are
first written into a buffer account, then verified in one instruction.

```mermaid
flowchart LR
    A[CreateAccountWithSeed<br/>+ first Write] --> B[Write × n<br/>3,800 bytes each]
    B --> C[(Buffer account<br/>signature ‖ message)]
    C --> D[Verify<br/>pk, context]
    D -->|valid| E[Success]
    D -->|invalid| F[Custom error 1]
```

- **Write** `[0][offset: u32][bytes]` stores bytes in the buffer. Only the
  key that created it may write, and never past its end.
- **Verify** `[1][pk: 32][context length][context][signature length: u16][message length: u32]`
  runs FIPS 205's `slh_verify` (Algorithm 24) over the buffer and fails with
  `invalidSignature` if the signature does not hold.
- **Close** `[2]` returns the buffer's rent to a recipient. Only the buffer's
  authority may close it.

The buffer handling (`Write`, reading the payload, `Close`), the byte helpers, the
error codes and the scratch layout come from lean-svm's SDK (`LeanSVM.Sdk`), so the
program itself is the FIPS 205 algorithms.

The program in
[`packages/slh-dsa-program`](packages/slh-dsa-program/README.md) mirrors the
specification in [`packages/slh-dsa-spec`](packages/slh-dsa-spec/README.md),
where every definition maps to a numbered algorithm in FIPS 205
([source notes](packages/slh-dsa-spec/source-notes/fips-205.md)).

## Layout

| Path | What |
| --- | --- |
| [`packages/slh-dsa-spec/`](packages/slh-dsa-spec/README.md) | `SlhDsa`: FIPS 205 verification over bytes; `SlhDsaTest`: the ACVP runner; source notes |
| [`packages/slh-dsa-program/`](packages/slh-dsa-program/README.md) | `SlhDsaProgram`: the on-chain program and its trust boundary |
| [`packages/slh-dsa-proof/`](packages/slh-dsa-proof/README.md) | `SlhDsaProof`: proofs that the program computes the specification |
| [`runbooks/`](runbooks/README.md) | Surfpool runbooks: deploy the program, send it NIST's vectors |
| [`scripts/acvp/`](scripts/acvp/README.md) | NIST's vectors, pinned by commit and hash, and the scripts that select them, turn them into a runbook and check the results |
| [`docs/`](docs/README.md) | Design records |

To refresh the vectors from NIST, at the pinned commit and with its hash
checked: `just vectors`.

## License

[Apache-2.0](LICENSE). Third-party material: [NOTICE.md](NOTICE.md).
