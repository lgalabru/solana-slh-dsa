import LeanSVM
import LeanSVM.Verify
import SlhDsa.Params

/-!
# The on-chain SLH-DSA-SHA2-128s verifier

A Solana program, compiled to sBPF by lean-svm, that computes `SlhDsa.verify SHA2_128s`
(FIPS 205, Algorithm 24) over bytes in program memory. Each definition names the FIPS 205
algorithm or member function it implements, as `SlhDsa.Spec` does.

A signature (7,856 bytes) and a message do not fit in a transaction, so they are written in chunks
into an upload buffer (`LeanSVM.UploadBuffer`), verified from there, and the buffer closed to get
its rent back.

| Tag | Instruction | Accounts | Data after the tag |
|---|---|---|---|
| 0 | Write  | buffer `[writable]`, authority `[signer]` | offset `u32` LE, bytes |
| 1 | Verify | buffer | `PK` (32), `|ctx|` (1), `ctx`, signature length `u16` LE, message length `u32` LE |
| 2 | Close  | buffer `[writable]`, authority `[signer]`, recipient `[writable]` | — |

The buffer's payload holds the signature, then the message. The first write claims the buffer for
its signer: create the account (owned by this program) and write to it in one transaction so
nobody else can claim it in between.
-/

open LeanSVM LeanSVM.Verify SlhDsa

namespace SlhDsaProgram

/-! ### Sizes

Computed at compile time from `SlhDsa.SHA2_128s`; each `svm_const` also proves `NAME.toNat_eq`,
linking the literal the program uses to the parameter it comes from. -/

svm_const N64 := SHA2_128s.n
svm_const A64 := SHA2_128s.a
svm_const K64 := SHA2_128s.k
svm_const D64 := SHA2_128s.d
svm_const HP64 := SHA2_128s.hp
svm_const LEN64 := SHA2_128s.len
svm_const LEN1_64 := SHA2_128s.len1
/-- A WOTS+ chain ends at position `w − 1`. -/
svm_const CHAIN_END := SHA2_128s.w - 1
svm_const PK64 := SHA2_128s.pkBytes
svm_const SIG64 := SHA2_128s.sigBytes
/-- Bytes of a FORS tree's part of the signature: the secret, then `a` siblings. -/
svm_const FORS_TREE_BYTES := (SHA2_128s.a + 1) * SHA2_128s.n
/-- Bytes of one XMSS signature: the WOTS+ signature, then `h'` siblings. -/
svm_const XMSS_BYTES := (SHA2_128s.len + SHA2_128s.hp) * SHA2_128s.n
svm_const WOTS_SIG_BYTES := SHA2_128s.len * SHA2_128s.n
svm_const ROOTS_BYTES := SHA2_128s.k * SHA2_128s.n
/-- Where `SIG_HT` starts: after `R` and the FORS signature. -/
svm_const HT_OFFSET := (1 + SHA2_128s.k * (1 + SHA2_128s.a)) * SHA2_128s.n
/-- `H_msg` output split (Algorithm 20, lines 9 to 11): `md`, then the tree and leaf indices. -/
svm_const MD_BYTES := (SHA2_128s.k * SHA2_128s.a + 7) / 8
svm_const TREE_BITS := SHA2_128s.h - SHA2_128s.hp

/-! ### Address types and errors -/

/-- The address types the verifier uses (FIPS 205, Section 4.2). -/
inductive AdrsType where
  | wotsHash | wotsPk | tree | forsTree | forsRoots

@[inline] def AdrsType.code : AdrsType → UInt8
  | .wotsHash => 0 | .wotsPk => 1 | .tree => 2 | .forsTree => 3 | .forsRoots => 4

/-- The program's errors, as clients see them in `Custom(code)`. The codes are part of the
interface: do not renumber. -/
svm_errors SlhDsaError where
  /-- The signature does not verify, or has the wrong length. -/
  | invalidSignature = 1
  /-- A write past the end of the buffer's payload. -/
  | writeOutOfBounds = 2
  /-- A write or close by a key that is not the buffer's authority. -/
  | wrongAuthority = 3

/-- The upload buffer's magic: `"SLHD"`. -/
abbrev BUFFER_MAGIC : UInt32 := 0x534c4844

/-! ### Scratch memory

One region at the start of the program heap, passed down to every function. It used to be a
stack allocation, but the hash slice descriptors hold pointers into it and lean-svm refuses
stack pointers that helpers reach through memory; heap pointers are plain addresses. `prefix` is the constant start of every tweakable hash,
`PK.seed ‖ toByte(0, 48) ‖ ADRSc` (FIPS 205, Section 11.2.1), so the compressed address lives
inside it and `F`, `H` and `T` hash it in place. -/

svm_scratch Scratch where
  /-- `PK.seed` (16), 48 zero bytes, `ADRSc` (22). -/
  | «prefix» : 86
  /-- The last SHA-256 output. -/
  | hash : 32
  /-- The value being chained or climbed. -/
  | cur : N64
  /-- What the current layer signs, then its root. -/
  | node : N64
  /-- `H_msg` (30 of 32 bytes used). -/
  | digest : 32
  /-- One WOTS+ digit per byte. -/
  | digits : LEN64
  /-- The inner SHA-256 of `H_msg`. -/
  | inner : 32
  /-- Zero bytes: the pure framing byte, then the MGF1 counter. -/
  | zeros : 8
  /-- Slice descriptors for `sol_sha256`. -/
  | slices : 6 * Slices.DESCRIPTOR_BYTES
  /-- WOTS+ chain ends, or the `k` FORS roots. -/
  | ends : WOTS_SIG_BYTES

-- The layout the program was measured with: a change here changes the compute cost.
example : Scratch.slices = 264 ∧ Scratch.ends = 360 ∧ Scratch.SIZE = 920 := by decide

/-- Where the scratch lives: the start of the program heap, which Solana maps for every invocation
(32 KiB at `0x300000000`). -/
abbrev HEAP : Ptr := 0x300000000

/-- The compressed address, inside the prefix. -/
abbrev ADRS : UInt64 := Scratch.«prefix» + 64

/-- Point slice `k` of the scratch's descriptors at the `len` bytes at `ptr`. -/
@[inline] def setSlice (scratch : Ptr) (k ptr len : UInt64) : SolanaM Unit :=
  Slices.set (scratch + Scratch.slices) k ptr len

/-- SHA-256 of the first `count` slices, into `hash`. -/
@[inline] def hashSlices (scratch : Ptr) (count : UInt64) : SolanaM Unit :=
  Slices.sha256 (scratch + Scratch.slices) count (scratch + Scratch.hash)

/-! ### Address member functions (FIPS 205, Table 3, compressed form) -/

@[inline] def setLayerAddress (scratch : Ptr) (l : UInt64) : SolanaM Unit :=
  storeU8 (scratch + ADRS) 0 l.toUInt8

@[inline] def setTreeAddress (scratch : Ptr) (t : UInt64) : SolanaM Unit :=
  storeBe64 (scratch + ADRS + 1) t

/-- Set the type and zero the 12 bytes after it. -/
@[inline] def setTypeAndClear (scratch : Ptr) (y : AdrsType) : SolanaM Unit := do
  storeU8 (scratch + ADRS) 9 y.code
  storeU32 (scratch + ADRS) 10 0
  storeU64 (scratch + ADRS) 14 0

@[inline] def setKeyPairAddress (scratch : Ptr) (i : UInt64) : SolanaM Unit :=
  storeBe32 (scratch + ADRS + 10) i

/-- `setChainAddress` and `setTreeHeight` write the same word. -/
@[inline] def setWord2 (scratch : Ptr) (i : UInt64) : SolanaM Unit :=
  storeBe32 (scratch + ADRS + 14) i

/-- `setHashAddress` and `setTreeIndex` write the same word. -/
@[inline] def setWord3 (scratch : Ptr) (i : UInt64) : SolanaM Unit :=
  storeBe32 (scratch + ADRS + 18) i

/-! ### Tweakable hashes (FIPS 205, Section 11.2.1)

`F`, `H` and `T_ℓ` are all `Trunc_n(SHA-256(PK.seed ‖ toByte(0, 48) ‖ ADRSc ‖ M))`. The prefix
is one slice in scratch; `M` is hashed where it lies. -/

/-- `out := Trunc_n(SHA-256(prefix ‖ x[0..xLen]))`: `F` (16 bytes) or `T_ℓ`. `out` may alias `x`. -/
@[noinline] def tweak1 (scratch out x xLen : Ptr) : SolanaM Unit := do
  setSlice scratch 1 x xLen
  hashSlices scratch 2
  copy16 out (scratch + Scratch.hash)

/-- `out := H(PK.seed, ADRS, left ‖ right)`, without copying the halves together. -/
@[noinline] def tweak2 (scratch out left right : Ptr) : SolanaM Unit := do
  setSlice scratch 1 left N64
  setSlice scratch 2 right N64
  hashSlices scratch 3
  copy16 out (scratch + Scratch.hash)

/-! ### Merkle climbs (the loops of Algorithms 11 and 17)

`cur` holds the leaf value on entry and the root on exit; `auth` holds the siblings, bottom first.
The tree index at height `j + 1` is `⌊start / 2^(j+1)⌋`, which is what the pseudocode's repeated
`getTreeIndex()/2` and `(getTreeIndex() − 1)/2` compute. -/

svm_for climb (scratch auth : Ptr) (start leafIndex height : UInt64) from j below height do
  setWord2 scratch (j + 1)
  setWord3 scratch (start >>> (j + 1))
  let cur := scratch + Scratch.cur
  let sibling := auth + j * N64
  if (leafIndex >>> j) &&& 1 == 0 then tweak2 scratch cur cur sibling
  else tweak2 scratch cur sibling cur

/-! ### WOTS+ (FIPS 205, Section 5) -/

/-- Algorithm 5, `chain`: apply `F` to `value` (in place) from position `j` up to `w − 1`. -/
svm_for chain (scratch value : Ptr) from j below CHAIN_END do
  setWord3 scratch j
  tweak1 scratch value value N64

/-- Algorithm 4 for the message digits: the nibbles of the 16-byte node, most significant first. -/
svm_for messageDigits (scratch : Ptr) from b below N64 do
  let byte := (← loadU8 (scratch + Scratch.node) b)
  storeU8 (scratch + Scratch.digits) (2 * b) (byte >>> 4)
  storeU8 (scratch + Scratch.digits) (2 * b + 1) (byte &&& 15)

/-- The checksum of Algorithm 8, lines 2 to 5: the sum of `w − 1 − digit` over the message digits. -/
def checksum (scratch : Ptr) (i acc : UInt64) : SolanaM UInt64 := do
  if _h : i < LEN1_64 then
    checksum scratch (i + 1) (acc + CHAIN_END - (← loadU8 (scratch + Scratch.digits) i).toUInt64)
  else pure acc
termination_by LEN1_64.toNat - i.toNat
decreasing_by exact LeanSVM.Loop.measure_dec ‹_›

/-- Copy each chain value of the signature into `ends` and chain it from its digit to the end
(Algorithm 8, lines 9 to 12). -/
svm_for chainAll (scratch sig : Ptr) from i below LEN64 do
  let slot := scratch + Scratch.ends + i * N64
  copy16 slot (sig + i * N64)
  setWord2 scratch i
  chain scratch slot (← loadU8 (scratch + Scratch.digits) i).toUInt64

/-- Algorithm 8, `wots_pkFromSig`: the WOTS+ public key the signature `sig` of the node reaches,
written to `cur`. The address holds the layer, tree and key pair on entry. -/
@[noinline] def wotsPkFromSig (scratch sig keypair : Ptr) : SolanaM Unit := do
  messageDigits scratch 0
  -- `csum << 4`, then its three nibbles: the top 12 bits of the two-byte `toByte(csum, 2)`
  let csum ← checksum scratch 0 0
  storeU8 (scratch + Scratch.digits) LEN1_64 (csum >>> 8 &&& 15).toUInt8
  storeU8 (scratch + Scratch.digits) (LEN1_64 + 1) (csum >>> 4 &&& 15).toUInt8
  storeU8 (scratch + Scratch.digits) (LEN1_64 + 2) (csum &&& 15).toUInt8
  chainAll scratch sig 0
  setTypeAndClear scratch .wotsPk
  setKeyPairAddress scratch keypair
  tweak1 scratch (scratch + Scratch.cur) (scratch + Scratch.ends) WOTS_SIG_BYTES

/-! ### XMSS and the hypertree (FIPS 205, Sections 6 and 7) -/

/-- Algorithm 11, `xmss_pkFromSig`, for layer `layer` of tree `tree`: the node in `NODE` is the
message, and the XMSS root replaces it. -/
@[noinline] def xmssPkFromSig (scratch sigXmss layer tree idx : Ptr) : SolanaM Unit := do
  setLayerAddress scratch layer
  setTreeAddress scratch tree
  setTypeAndClear scratch .wotsHash
  setKeyPairAddress scratch idx
  wotsPkFromSig scratch sigXmss idx
  setTypeAndClear scratch .tree
  climb scratch (sigXmss + WOTS_SIG_BYTES) idx idx HP64 0
  copy16 (scratch + Scratch.node) (scratch + Scratch.cur)

/-- Algorithm 13, `ht_verify`, lines 1 to 14: one XMSS layer per step, the bottom one at the
leaf `idxLeaf`, each one above at the leaf the tree index below it gives. -/
svm_for htLayers (scratch sigHt : Ptr) (idxTree idxLeaf : UInt64) from j below D64 do
  let leaf := if j == 0 then idxLeaf else (idxTree >>> ((j - 1) * HP64)) &&& ((1 <<< HP64) - 1)
  xmssPkFromSig scratch (sigHt + j * XMSS_BYTES) j (idxTree >>> (j * HP64)) leaf

/-! ### FORS (FIPS 205, Section 8) -/

/-- Algorithm 4 for FORS: index `i` (12 bits, most significant first) of `md`. -/
@[inline] def forsIndex (scratch : Ptr) (i : UInt64) : SolanaM UInt64 := do
  let bit := i * A64
  let w ← loadBe16 (scratch + Scratch.digest + (bit >>> 3))
  pure ((w >>> (16 - (bit &&& 7) - A64)) &&& ((1 <<< A64) - 1))

/-- Algorithm 17, lines 2 to 20: the root of each FORS tree, written to `ends[i]`. The address
holds the tree and key pair on entry. -/
svm_for forsRoots (scratch sigFors : Ptr) from i below K64 do
  let index ← forsIndex scratch i
  let start := (i <<< A64) + index
  let tree := sigFors + i * FORS_TREE_BYTES
  setWord2 scratch 0
  setWord3 scratch start
  tweak1 scratch (scratch + Scratch.cur) tree N64
  climb scratch (tree + N64) start index A64 0
  copy16 (scratch + Scratch.ends + i * N64) (scratch + Scratch.cur)

/-! ### SLH-DSA (FIPS 205, Algorithms 20 and 24) -/

/-- `H_msg(R, PK.seed, PK.root, M')` with `M' = 0 ‖ |ctx| ‖ ctx ‖ M` (Algorithm 24, line 4, and
Section 11.2.1), into the digest scratch. `ctx` points at the length byte, followed by the context.
MGF1 needs one block: `m = 30 ≤ 32`. -/
@[inline] def hMsg (scratch R pk ctx msg msgLen : Ptr) : SolanaM Unit := do
  let ctxLen := (← loadU8 ctx 0).toUInt64
  setSlice scratch 0 R N64
  setSlice scratch 1 pk PK64
  setSlice scratch 2 (scratch + Scratch.zeros) 1
  setSlice scratch 3 ctx (1 + ctxLen)
  setSlice scratch 4 msg msgLen
  hashSlices scratch 5
  copy16 (scratch + Scratch.inner) (scratch + Scratch.hash)
  copy16 (scratch + Scratch.inner + 16) (scratch + Scratch.hash + 16)
  setSlice scratch 1 pk N64
  setSlice scratch 2 (scratch + Scratch.inner) 32
  setSlice scratch 3 (scratch + Scratch.zeros) 4
  hashSlices scratch 4
  copy16 (scratch + Scratch.digest) (scratch + Scratch.hash)
  copy16 (scratch + Scratch.digest + 16) (scratch + Scratch.hash + 16)

/-- Algorithm 24, `slh_verify(M, SIG, ctx, PK)`, for a signature of the right length (the caller
checks it); fails with `invalidSignature` if the signature is not valid. -/
def verify (scratch pk ctx msg msgLen sig : Ptr) : SolanaM Unit := do
  -- zero the hash prefix padding and the zero bytes, and copy `PK.seed` in
  forU8Zero scratch
  copy16 (scratch + Scratch.«prefix») pk
  hMsg scratch sig pk ctx msg msgLen
  -- Algorithm 20, lines 9 to 13: `md`, then the tree and leaf indices
  let d := scratch + Scratch.digest
  let idxTree := (← loadBe56 (d + MD_BYTES)) &&& ((1 <<< TREE_BITS) - 1)
  let idxLeaf := (← loadBe16 (d + MD_BYTES + 7)) &&& ((1 <<< HP64) - 1)
  -- every tweakable hash from here on starts with the prefix slice
  setSlice scratch 0 (scratch + Scratch.«prefix») Scratch.prefix_LEN
  -- Algorithm 20, lines 14 to 17, and Algorithm 17, lines 21 to 24: the FORS public key
  setLayerAddress scratch 0
  setTreeAddress scratch idxTree
  setTypeAndClear scratch .forsTree
  setKeyPairAddress scratch idxLeaf
  forsRoots scratch (sig + N64) 0
  setTypeAndClear scratch .forsRoots
  setKeyPairAddress scratch idxLeaf
  tweak1 scratch (scratch + Scratch.node) (scratch + Scratch.ends) ROOTS_BYTES
  -- Algorithm 13: the hypertree, then compare with `PK.root`
  htLayers scratch (sig + HT_OFFSET) idxTree idxLeaf 0
  SolanaM.require (← eq16 (scratch + Scratch.node) (pk + N64)) SlhDsaError.invalidSignature.err
where
  /-- Zero bytes 16 to 64 of the prefix and the zero bytes: the stack is not cleared for us. -/
  forU8Zero (scratch : Ptr) : SolanaM Unit := do
    storeU64 scratch 16 0
    storeU64 scratch 24 0
    storeU64 scratch 32 0
    storeU64 scratch 40 0
    storeU64 scratch 48 0
    storeU64 scratch 56 0
    storeU64 scratch Scratch.zeros 0

/-! ### Instructions -/

/-- `Verify`: succeed only if the buffer's payload holds a valid signature, then the message.
`args = [PK][|ctx|][ctx][signature length u16][message length u32]`. -/
def processVerify (buffer : AccountView) (programId : Ptr) (args : LeanSVM.ByteSlice) :
    SolanaM Unit := do
  let payload ← UploadBuffer.payload buffer programId BUFFER_MAGIC
  SolanaM.require (args.len >= PK64 + 1) Err.invalidInstructionData
  let pk := args.ptr
  let ctx := pk + PK64
  let ctxLen := (← loadU8 ctx 0).toUInt64
  SolanaM.require (args.len == PK64 + 1 + ctxLen + 6) Err.invalidInstructionData
  let sigLen := (← loadU16 (ctx + 1 + ctxLen) 0).toUInt64
  let msgLen := (← loadU32 (ctx + 1 + ctxLen) 2).toUInt64
  SolanaM.require (sigLen + msgLen <= payload.len) Err.invalidInstructionData
  -- Algorithm 20, lines 1 to 3: a signature of the wrong length is invalid
  SolanaM.require (sigLen == SIG64) SlhDsaError.invalidSignature.err
  verify HEAP pk ctx (payload.ptr + SIG64) msgLen payload.ptr

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (_, ix, _) ← Input.parse1 input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let tag ← loadU8 ix.ptr 0
  let args : LeanSVM.ByteSlice := { ptr := ix.ptr + 1, len := ix.len - 1 }
  if tag == 0 then
    let (buffer, authority, _, programId) ← Input.parse2 input
    UploadBuffer.write buffer authority programId args BUFFER_MAGIC
      SlhDsaError.writeOutOfBounds.err SlhDsaError.wrongAuthority.err
  else if tag == 1 then
    let (buffer, _, programId) ← Input.parse1 input
    processVerify buffer programId args
  else if tag == 2 then
    let (buffer, authority, recipient, _, programId) ← Input.parse3 input
    UploadBuffer.close buffer authority recipient programId BUFFER_MAGIC
      SlhDsaError.wrongAuthority.err
  else
    SolanaM.fail Err.invalidInstructionData

end SlhDsaProgram
