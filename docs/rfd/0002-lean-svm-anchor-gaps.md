# RFD 0002: What lean-svm needs to replace Anchor

State: discussion
Authors: Ludo Galabru · Started: 2026-12-10

## Problem

This project doubles as a test of lean-svm as a framework for real programs.
Anchor gives Rust developers declarative accounts, instruction dispatch, typed
errors, an IDL and generated clients. lean-svm's typed layer (`svm_struct`,
`svm_accounts`, `svm_dispatch`, `TypedCpi`) covers part of this and adds what
Anchor cannot: proofs about the compiled program. Each gap we hit while building
the verifier is logged here, then fixed in the fork
([lgalabru/lean-svm](https://github.com/lgalabru/lean-svm)) and offered upstream.

## Sketch

Anchor feature by feature, what lean-svm has today:

| Anchor | lean-svm today | Gap |
|---|---|---|
| `#[account]` structs | `svm_struct`: layout, accessors, frame proofs | — (used for the buffer header) |
| `#[derive(Accounts)]` checks | `svm_accounts`: signer, writable, owned + size | One account list per program: `Write` and `Verify` take different accounts, so the program parses accounts twice by hand |
| `#[program]` dispatch | `svm_dispatch` | Discriminator convention, to review |
| `#[error_code]` | `Err.custom code` | No named error enum, nothing for clients to decode errors with |
| `init`, `seeds`, `bump` | `TypedCpi` System CPIs, PDA helpers | Declarative `init` and PDA constraints |
| Variable-length accounts | — | Large buffers written in chunks (this project needs it) |
| IDL | — | Generate an IDL from the declarations |
| TypeScript client | — | Generate instruction builders from the IDL |

## Open questions

Each is resolved by building the verifier and recording what we had to write by
hand that a declaration should have produced.

- Can `svm_accounts` express a different account list per instruction?
- Does the IDL fall out of `svm_struct`, `svm_accounts` and `svm_dispatch`, or do
  they need more metadata (names, docs, argument types)?
- Is Codama's IDL format the right target, so existing client generators work unchanged?

## Risks

The fork drifts from upstream if changes are not offered back quickly; upstream
moves fast (several commits a day in December 2026).

## What we learned

- 2026-12-10, building the verifier (ADR 0001). Each item is a change for the fork:
  - **Compile-time constants: done in the fork.** A constant derived from a parameter
    (`SIG_LEN.toUInt64`, where `SIG_LEN` sums a list) compiled to a list computation on chain,
    which the compiler refuses. `svm_const NAME := e` (branch `feat/const-and-loop`) evaluates `e`
    at build time, emits a `UInt64` literal, and proves `NAME.toNat_eq : NAME.toNat = e`.
  - **Bounded loops: done in the fork.** The library's `forRange` takes a closure and is not
    lowered, so every loop was hand-written tail recursion with a termination proof.
    `svm_for f binders from i below bound do body` writes both. Loops that return a value still
    need the long form (`svm_fold` would cover them).
  - **Multi-slice hashing: open.** Hashing pieces without copying them needs slice descriptors
    written by hand (`setSlice`, `hashSlices`). A library call taking a list of `(ptr, len)`
    would serve `sol_sha256`, `sol_blake3` and the other hash syscalls.
  - **Scratch layouts: open.** Stack pointers cannot escape the function that allocated them,
    so scratch memory is one region with hand-numbered offsets. An `svm_struct` for stack memory,
    with byte-array fields, would name the fields and check that they do not overlap.
  - **Stack offsets must be boundable.** A helper reading the stack at a parameter-dependent
    offset (a byte loader whose width was a parameter) is refused by lean-svm's soundness gate.
    The message is clear; fixed-width loaders fixed it.
  - **Five register arguments.** sBPF passes five arguments in registers; lean-svm spills the
    rest to the stack on every call. A 7-argument hash helper called on every hash cost 6%
    extra CU. Keeping constant inputs in scratch memory, and setting only the changing address
    words in the loops, keeps hot calls within five.
  - **Per-instruction accounts and arguments: open.** `Write` and `Verify` take different
    accounts and arguments, parsed by hand; the entrypoint parses the accounts twice.
  - **Variable-length data: open.** The signature and message are written in chunks to a buffer
    with bounds and authority checks, all by hand. A library module for upload buffers would
    serve any program that takes large inputs.
  - **Works well:** `svm_struct` for the buffer header, enums for closed sets (address types,
    errors) with no cost, `Err.custom` for program errors, and `--certify`.
- 2026-12-10: lean-svm models `sol_sha256` with a kernel-checked spec (`sysSha256_spec`) over the
  same `Sha256.hash` the specification uses, so the specification and the program share one hash
  definition.
