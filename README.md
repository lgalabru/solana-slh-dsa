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

> [!IMPORTANT]
> This repository is purely experimental: a study of what Lean and lean-svm can
> do, not a product. Do not use it, deploy it to mainnet, or build on it. It has
> not been audited, nothing proves that the program computes the specification,
> its interfaces will change without notice, and it is provided "as is", without
> warranties of any kind. See [what is and is not established](packages/slh-dsa-program/TRUST.md).

| | |
| --- | --- |
| **Specification** | FIPS 205 verification in Lean: 56 of 56 NIST ACVP vectors agree (SHA2-128s and SHA2-128f, pure and internal interfaces) |
| **Program** | SLH-DSA-SHA2-128s, pure interface: 14 of 14 NIST vectors agree on chain, about 410,000 compute units per verification, 8.4 KB certified build |
| **Compilation** | lean-svm's `--certify` passes; the certified build is the one deployed |
| **Proof of equivalence** | Not started |

## Run it

You need [elan](https://github.com/leanprover/elan) (Lean),
[Surfpool](https://surfpool.run), the
[Solana CLI](https://solana.com/docs/intro/installation), Python 3,
[just](https://just.systems), and the lean-svm fork cloned next to this
repository:

```sh
git clone -b feat/const-and-loop https://github.com/lgalabru/lean-svm ../lgalabru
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
you: about 1.35 SOL, mostly rent for the 14 buffers.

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
| [253](scripts/acvp/vectors/slh-dsa-sigver.json#L311) | invalid signature - too small | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/xJv4NMLkPxRrLBG5w8uznTh7fKPivmSLVnAJsW7wh3PTdpRc4XWeatR6T9rh2nWjD9AYdtcFdFkdqtmYzQoKwxk?cluster=devnet) | — |
| [254](scripts/acvp/vectors/slh-dsa-sigver.json#L322) | modified signature - SIGHT | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/4nRHbjvWybgRPviB4q47feQ9uN6y6qNw33M4AfyrtU1EMx3VLzCcSXGQ3t1Uy12TACxrM9WUEHEqgvU1c4uUGRbd?cluster=devnet) | — |
| [255](scripts/acvp/vectors/slh-dsa-sigver.json#L333) | modified signature - R | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/3LX2L3TCFgnRoqQ78wL5M7dd9j1XoYuJhWraHq2vrYJBDiNjVys3UjqHYJY9xAFqG99oNrvb94d7UcsHfrnXkqUz?cluster=devnet) | — |
| [256](scripts/acvp/vectors/slh-dsa-sigver.json#L344) | modified message | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/4iC914dPrbw9fuwCkxV1cEMtzpn1secU9LUthzEZdajgoaFWkSSo77cJf9o7uUA6so649qk1MvZ4wA4giZwFE3Rk?cluster=devnet) | — |
| [257](scripts/acvp/vectors/slh-dsa-sigver.json#L355) | invalid signature - too small | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/4caNR5RiZANh6RzW7w5v5M35wFFtKZfsmp59hbGQGqDpsnHTtnwBXzKGUMFCi97Uugj5BdoeU2R1HKkb1QLdpd8r?cluster=devnet) | — |
| [258](scripts/acvp/vectors/slh-dsa-sigver.json#L366) | valid signature and message - signature should verify successfully | ✅ valid | [🟢 verified](https://explorer.solana.com/tx/9XsqRdW8U9t6wpdT2JoddFmKGEKWytuWBj2nu588CjoXfnc77URqK81T3FfRM6XVNYxNuCe3nLWnpGxTrSdsCj9?cluster=devnet) | [404,170](https://explorer.solana.com/tx/9XsqRdW8U9t6wpdT2JoddFmKGEKWytuWBj2nu588CjoXfnc77URqK81T3FfRM6XVNYxNuCe3nLWnpGxTrSdsCj9?cluster=devnet) |
| [259](scripts/acvp/vectors/slh-dsa-sigver.json#L377) | modified signature - SIGFORS | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/4r1mCZJhQMQbHtAeH8GjXvRhD9VhxgGJctr6nDBPzFudqN7ojgb1fL5mKTcR2cUMGFcV3Si4vDyzHi4fPFtunt6L?cluster=devnet) | — |
| [260](scripts/acvp/vectors/slh-dsa-sigver.json#L388) | invalid signature - too large | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/21cRZw8oK3rqWpWRGUiyJ5SFf1MF91BMbfNbKTM5HxSwkhcLp4hY9QTEm8MFd1v8skZQtH19UPDj5bBPTPiuuH6j?cluster=devnet) | — |
| [261](scripts/acvp/vectors/slh-dsa-sigver.json#L399) | modified message | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/5Zc8U2dvreNPQHV1biReZbGXUHQdWBGGyasS7CCtxMSPZo6v5macZPprFMWshYFLr5fFfQi1rycMWFxguh87Vn7w?cluster=devnet) | — |
| [262](scripts/acvp/vectors/slh-dsa-sigver.json#L410) | modified signature - R | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/3pYs37M6ihhijqESDH4AVdA8HPi2dkP16BQGHEMgwQKkahzBPp3uvsZLBobPgp57gq6k7tWDrDsG89jcpYgTNWsY?cluster=devnet) | — |
| [263](scripts/acvp/vectors/slh-dsa-sigver.json#L421) | valid signature and message - signature should verify successfully | ✅ valid | [🟢 verified](https://explorer.solana.com/tx/4cB29DfpwR6WgnRLoJ3i3MnRka963SPmhP7dKngv1rr5tvG252bDBgPypy8QgZQL4pDLBNHXusJ9DfAEHqjciRNB?cluster=devnet) | [415,666](https://explorer.solana.com/tx/4cB29DfpwR6WgnRLoJ3i3MnRka963SPmhP7dKngv1rr5tvG252bDBgPypy8QgZQL4pDLBNHXusJ9DfAEHqjciRNB?cluster=devnet) |
| [264](scripts/acvp/vectors/slh-dsa-sigver.json#L432) | invalid signature - too large | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/zvgmi4VbCnZVDgpLFykVfrdJSEt9B6TJ8guYM7k5r4uRCcFXriDjKnEcvwt1segD4bQAhSQuQGKWCBF1CGtm2SJ?cluster=devnet) | — |
| [265](scripts/acvp/vectors/slh-dsa-sigver.json#L443) | modified signature - SIGHT | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/3ZndPTSH8fRVpkyFbhS4DbJdzwZc631gGBcu4YyLTE6EqzsBsF46bN4aMfyNj5aWvHyWGsbqoGwihtD8Tgz15RWG?cluster=devnet) | — |
| [266](scripts/acvp/vectors/slh-dsa-sigver.json#L454) | modified signature - SIGFORS | ❌ invalid | [🔴 rejected](https://explorer.solana.com/tx/63UTvcG9iQo4qdQy1DNMcBPvisHhVHeXVr9nPk2SzuvyyGsm7GskP5kKioDKx8zSKKxxSjUkXhYhpKCZqonaVhUt?cluster=devnet) | — |
| — | A write past the end of the buffer | ❌ refused | [🔴 refused](https://explorer.solana.com/tx/26Db8kELcVG9UTStz8QmTkztX3N6DCZ9mQKDVqLzZ89xmAJdjRoaaPmotGU7EEK2DQneFUXaeBDQQaNrrgbkpiMy?cluster=devnet) | — |
| — | A write by a key that is not the buffer's authority | ❌ refused | [🔴 refused](https://explorer.solana.com/tx/ErDSXkqptyx6KCU9ZNFp4N5eKboBH3bKYjDXUCgQ5Usb6ERfh4xcBfF3pGjThMQejQsY3XzD9VZ7PANPS2daEgQ?cluster=devnet) | — |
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
| [`runbooks/`](runbooks/README.md) | Surfpool runbooks: deploy the program, send it NIST's vectors |
| [`scripts/acvp/`](scripts/acvp/README.md) | NIST's vectors, pinned by commit and hash, and the scripts that select them, turn them into a runbook and check the results |
| [`docs/`](docs/README.md) | Design records |

To refresh the vectors from NIST, at the pinned commit and with its hash
checked: `just vectors`.

## License

[Apache-2.0](LICENSE). Third-party material: [NOTICE.md](NOTICE.md).
