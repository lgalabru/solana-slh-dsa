# slh-dsa-program

The on-chain verifier: SLH-DSA-SHA2-128s, pure interface (FIPS 205, Algorithm 24), compiled to
sBPF by lean-svm. `SlhDsaProgram.Verifier` names, for each definition, the FIPS 205 algorithm or
address member function it implements.

| Tag | Instruction | Accounts | Data after the tag |
|---|---|---|---|
| 0 | `Write` | buffer `[writable]`, authority `[signer]` | offset `u32` LE, bytes |
| 1 | `Verify` | buffer | `PK` (32), `|ctx|` (1), `ctx`, signature length `u16` LE, message length `u32` LE |
| 2 | `Close` | buffer `[writable]`, authority `[signer]`, recipient `[writable]` | — |

The buffer is an upload buffer from lean-svm's SDK (`LeanSVM.UploadBuffer`): a program-owned
account with a magic `u32` at 0 (zero until the first write), the authority at 8, then the payload
at 40, which holds the signature followed by the message. The first `Write` claims the buffer for
its signer; later writes and `Close` must come from that signer. Create the account and write to
it in the same transaction, so nobody can claim it in between. `Close` moves the rent to the
recipient (which may be the authority itself) and marks the buffer closed for the rest of the
transaction.

Custom errors (`svm_errors SlhDsaError`): `1` invalid signature, `2` write out of bounds, `3`
wrong authority. A signature of
the wrong length is an invalid signature, as in Algorithm 20.

Build with `just program`; deploy and test on a surfnet with `just test-surfnet` ([runbooks](../../runbooks/README.md)). [`TRUST.md`](TRUST.md) states what a
passing verification does and does not establish.
