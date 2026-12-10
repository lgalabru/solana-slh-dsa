# Runbooks

[Surfpool](https://surfpool.run) runbooks, with two environments in `txtx.yml`: `localnet` (a
surfnet on port 8899) and `devnet`. Both use a throwaway payer, `build/payer-keypair.json`, made
by `just program`; no personal wallet is involved.

txtx loads `<name>.<environment>.tx` only for that environment, which is how funding differs:

| Environment | How the payer is funded | Files |
|---|---|---|
| `localnet` | By the runbooks, with a `svm::setup_surfnet` cheatcode, so they work under a plain `surfpool start` | `deployment/fund.localnet.tx`, `vectors/fund.localnet.tx` |
| `devnet` | By you, before the run: `just fund-devnet` prints the address and checks the balance. The vectors runbook's `fund` step then sends the intruder key the SOL for its one fee | `vectors/fund.devnet.tx` |

| Runbook | What | Run |
|---|---|---|
| [`deployment`](deployment/main.tx) | Deploys the certified build, `build/slh_dsa.cert.so`, with its program keypair `build/slh_dsa-keypair.json` (both from `just program`) | `just deploy` |
| `vectors` | Sends NIST's 14 SLH-DSA-SHA2-128s ACVP vectors to the deployed verifier: per vector, create the buffer and write the signature and message, then `Verify`. Then two writes the program must refuse: past a buffer's end, and by a second throwaway key (`build/intruder-keypair.json`) that is not its authority | `just runbooks`, then `surfpool run vectors -u --env <environment>` |

`just test-surfnet` does all of it on a surfnet it starts if none is listening, then runs
[`scripts/acvp/check.py`](../scripts/acvp/check.py), which compares each `Verify` with NIST's
verdict. `just test-devnet` does the same on devnet and publishes the results table in the
top-level README.

## The vectors runbook is generated

Runbooks have no loops or file reads, so [`scripts/acvp/runbook.py`](../scripts/acvp/runbook.py)
writes `vectors/main.tx`, and a `fund.<environment>.tx` and `signers.<environment>.tx` per
environment, from `scripts/acvp/vectors/slh-dsa-sigver.json`. All are ignored by Git: they embed the local program and payer keys, and a fresh seed nonce so
the runbook can run again on the same surfnet.

Each `Verify` is sent without preflight, so an invalid vector lands as a failed transaction
instead of aborting the runbook; its signature is a runbook output, and `check.py` reads the
outcome from the cluster.

## v1 transactions

Every `svm::process_instructions` action in the vectors runbook sets `transaction_version = "v1"`
(SIMD-0385: up to 4,096 bytes), which txtx supports from [solana-foundation/txtx#435](https://github.com/solana-foundation/txtx/pull/435).
In a v1 transaction, compute budget instructions are no-ops: `Verify` sets
`compute_unit_limit` in the transaction's config instead. `check.py` fetches the transactions with
`maxSupportedTransactionVersion: 1` and the `base64` encoding, since `json` cannot render v1.

## txtx behaviors the generator works around

Found while writing these runbooks (txtx-addon-network-svm 0.3.23, Surfpool 1.6.1):

- **System program id read as hex.** The literal `11111111111111111111111111111111` is all hex
  digits, so `to_pubkey` decodes it as 16 bytes and panics. The generator uses
  `svm::system_program_id()`.
- **Shared signer constructs panic.** Two `svm::process_instructions` actions with the same
  signer construct panic at `process_instructions.rs:146` (no signer state). The generator
  declares one payer construct per action, all on the same keypair.
- **No explicit fee payer.** `process_instructions` builds `Message::new(&instructions, None)`,
  so Solana picks the writable signer with the lowest public key as fee payer. With a second
  signer (a new account), that can be an unfunded key. The generator creates buffers with
  `CreateAccountWithSeed` from the payer, so each transaction has a single signer.
