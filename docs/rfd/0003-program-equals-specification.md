# RFD 0003: Proving the program computes the specification

State: adopted ([ADR 0001](../adr/0001-onchain-verifier.md))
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
| Layer | Program | Specification | Module |
|---|---|---|---|
| 0. Memory | stores, word copies, `readBytes`, frames (`Changes`), big-endian loads | bytes, `toInt`, `base2b`, `chunks` | `Memory`, `Frame`, `Store`, `Loads`, `Bytes`, `Lists` |
| 1. Tweakable hashes | `tweak1`, `tweak2`, `copy16` | `thash` (`F`, `H`, `T_ℓ`) | `Hash`, `Steps` |
| 2. Addresses | `setLayerAddress` … `setWord3`, `setTypeAndClear` | `Adrs` updates, `Adrs.compress` | `Address` |
| 3. WOTS+ | `chain`, `messageDigits`, `checksum`, `chainAll`, `wotsPkFromSig` | `chain`, `wotsDigits`, Algorithm 8 | `Wots` |
| 4. Trees | `climb`, `xmssPkFromSig`, `htLayers`, `forsIndex`, `forsRoots` | `climb`, Algorithms 11, 13, 17 | `Tree` |
| 5. Digest and instruction | `hMsg`, `verify`, `processVerify` | `hMsg`, `verifyInternal`, `verify` | `Message`, `Verify` |

All layers are proved. The top theorems are `SlhDsaProof.verify_spec` and
`SlhDsaProof.processVerify_spec`.

The invariant that threads through the layers is `PrefixHolds s scratch seed adrs`: the scratch
prefix holds `PK.seed ‖ toByte(0, 48) ‖ ADRSc` for the current address, and slice descriptor 0
points at it. Layer 1 consumes it; layer 2 shows each setter moves it from one `Adrs` to the
updated one; the loops carry it as their invariant.

Each layer also states which bytes it changes (a frame), so a caller knows what it keeps: the
signature in the buffer, the digest, the values the loops have not reached yet.

## Open questions

Settled; see "What we learned". What remains open is outside this RFD: proving lean-svm's front
end, and modelling the entrypoint's input parsing so the buffer and instruction-data checks
become part of the theorem rather than its hypotheses.

## Risks

- **Model drift.** A proof about lean-svm's model is only as good as the model. Upstream changes
  to `SvmState` or `sysSha256` could break the proofs; that is the point (they would no longer
  hold), but the fork must follow upstream.
- **Proof brittleness.** The memory proofs lean on `simp` and `omega` over concrete offsets. A
  layout change (`svm_scratch`) breaks them; `example`s in `Verifier.lean` pin the offsets so the
  break shows in the program first.

## What we learned

- 2026-12-10, the rest of the layers, to `processVerify_spec`:
  - **Frames made the layers compose.** Every step is stated as "these scratch offsets may
    change" (`Changes S W s s'`) plus the bytes it leaves. A loop's frame is the union of its
    body's, and a caller reads anything outside it unchanged. Signature, key and message bytes
    sit outside the scratch, so no step can touch them.
  - **Loops are induction on the remaining count.** `svm_for` unfolds to `if j < bound then … else
    pure ()`; each loop lemma is proved by induction on `bound − j`, generalizing over the state.
    lean-svm's loop tactics were not needed.
  - **The specification's folds needed a bridge, the program's loops did not.** The hypertree in
    the specification folds over `zipIdx` of `chunks`; an explicit recursion (`htLoop`) that
    matches the program was proved equal to it once (`htVerify_eq`). The other folds matched the
    program's loops directly, after a `chunks` lemma (`chunks_readBytes`).
  - **Closed forms over `toInt`.** One window lemma (`toInt_window`) gave the WOTS+ nibbles, the
    checksum digits, the FORS 12-bit indices and the tree and leaf indices.
  - **Where the program writes arbitrary bytes, the proof quantifies over them.** The address
    bytes are uninitialized when `verify` first builds the prefix; `toByte_toInt` reads any 22
    bytes as the compressed form of some address (`adrsOf`), and the setters overwrite every
    field before the first hash.
  - **Abort cases.** A signature of the wrong length is refused by both the program and
    `verifyInternal` (`verify_wrong_length`). The buffer and instruction-data checks are
    interface checks with no counterpart in FIPS 205, so they are hypotheses.
  - **No Mathlib.** Core `omega`, `simp` and a few hand rewrites sufficed; `ring` and `nlinarith`
    would have shortened the byte arithmetic, at the cost of a large dependency.
  - **Size.** About 3,100 lines of proof, all of it kernel-checked with no `sorry`,
    `native_decide` or `bv_decide`.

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
    site in `Verifier.lean` meets them, and the layers above discharge them.
