# RFD 0003: Proving the program computes the specification

State: discussion
Authors: Ludo Galabru · Started: 2026-12-10

## Problem

The on-chain verifier agrees with NIST on 14 vectors, but nothing shows it agrees on every input.
The goal is one theorem: for any buffer and instruction data, `Verify` succeeds if and only if
`SlhDsa.verify SHA2_128s pk M sig ctx` is true. Combined with lean-svm's `--certify`, which checks
that the deployed sBPF behaves like the Lean program, that makes the specification the only
code a reader has to trust, and the specification follows FIPS 205 line by line.

What the proof still assumes, either way: lean-svm's model of memory and of `sol_sha256`
(`sysSha256_spec` says it computes `LeanSVM.Sha256.hash`, which is checked against NIST's SHA-256
vectors but is itself a model), and that the Solana runtime matches that model.

## Sketch

Bottom up, each layer stated against `SlhDsa.Spec` and proved in `packages/slh-dsa-proof`:

| Layer | Program | Specification | State |
|---|---|---|---|
| 0. Memory | `copy16`, word reads and writes, `readBytes` | bytes | Done: `SlhDsaProof.Memory` |
| 1. Tweakable hashes | `tweak1` | `thash` (`F`, `T_ℓ`) | `tweak1` done: `SlhDsaProof.tweak1_spec`; `tweak2` (`H`) open |
| 2. Addresses | `setLayerAddress` … `setWord3` | `Adrs` field updates, then `Adrs.compress` | Open |
| 3. Loops | `chain`, `climb`, `messageDigits`, `checksum` | `chain`, `climb`, `wotsDigits` | Open |
| 4. Trees | `wotsPkFromSig`, `xmssPkFromSig`, `htLayers`, `forsRoots` | Algorithms 8, 11, 13, 17 | Open |
| 5. Instruction | `hMsg`, `verify`, `processVerify` | `hMsg`, `verifyInternal`, `verify` | Open |

The invariant that threads through the layers is `PrefixHolds s scratch seed adrs`: the scratch
prefix holds `PK.seed ‖ toByte(0, 48) ‖ ADRSc` for the current address, and slice descriptor 0
points at it. Layer 1 consumes it; layer 2 shows each setter moves it from one `Adrs` to the
updated one; the loops carry it as their invariant.

Each layer also states which bytes it changes (a frame), so a caller knows what it keeps: the
signature in the buffer, the digest, the values the loops have not reached yet.

## Open questions

- **Loops.** `svm_for` unfolds to well-founded recursion. Does lean-svm's `LoopAuto` tactics fit
  these loops, or is induction on the counter simpler? `chain` settles it: it is the smallest loop.
- **The digits.** The spec computes `base_2b` in closed form (`toInt X / 2^… % 2^b`); the program
  reads nibbles and 12-bit fields. Equal for the lengths used; the proof needs `toInt` of a
  byte list, done once.
- **Abort cases.** Every `require` in `processVerify` must map to `verify` returning false or to
  an input the spec does not accept (wrong lengths). Which ones are interface checks outside the
  spec, and stated as preconditions instead?
- **Effort.** Layer 1 took one session, most of it on the memory lemmas (now reusable). The
  loops and trees are the bulk; an estimate waits for `chain`.

## Risks

- **Model drift.** A proof about lean-svm's model is only as good as the model. Upstream changes
  to `SvmState` or `sysSha256` could break the proofs; that is the point (they would no longer
  hold), but the fork must follow upstream.
- **Proof brittleness.** The memory proofs lean on `simp` and `omega` over concrete offsets. A
  layout change (`svm_scratch`) breaks them; `example`s in `Verifier.lean` pin the offsets so the
  break shows in the program first.

## What we learned

- 2026-12-10, layer 0 and `tweak1`:
  - lean-svm's model was enough: `sysSha256_spec` gives the digest and a frame, `readSliceVec`
    defines exactly what the hash reads, and lemmas for word writes outside a range exist.
  - The word copy (`writeU64 dst (readU64 src)` reads back as `src`) first went through with
    `bv_decide`, which adds an axiom trusting Lean's compiler. It is now proved bit by bit in the
    kernel, so `tweak1_spec` depends on `propext`, `Classical.choice` and `Quot.sound` only, the
    bar lean-svm's own hygiene audit sets. A `#guard_msgs` test keeps it there.
  - Hypotheses the program must meet for `tweak1`: an 8-byte-aligned scratch that does not wrap
    around the address space, an input that does not overlap the slice descriptor being written,
    and an output inside scratch past the hash buffer, clear of the slice descriptors. Every call
    site in `Verifier.lean` meets them; layer 4 will discharge them.
