# ACVP

NIST's official SLH-DSA test vectors, from its Automated Cryptographic Validation Protocol, and the
scripts that use them.

| Path | What | Run |
|---|---|---|
| [`vectors/slh-dsa-sigver.json`](vectors/slh-dsa-sigver.json) | The SHA2-128s and SHA2-128f signature-verification vectors, pure and internal interfaces (56; 8 valid) | — |
| [`vectors/SOURCE`](vectors/SOURCE) | Where they come from: repository, commit, file and its SHA-256 | — |
| [`extract.py`](extract.py) | Selects those vectors from NIST's file | `just vectors` |
| [`runbook.py`](runbook.py) | Writes the Surfpool `vectors` runbook from them | `just runbooks` |
| [`check.py`](check.py) | Compares each `Verify` on the surfnet with NIST's verdict; reports CU | `just test-surfnet` |

The specification runs the same file directly: `just test-spec`.
