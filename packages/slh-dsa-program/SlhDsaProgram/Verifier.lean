import LeanSVM
import LeanSVM.Verify
import SlhDsa.Params

/-!
# The on-chain SLH-DSA-SHA2-128s verifier

A Solana program, compiled to sBPF by lean-svm, that computes `SlhDsa.verify SHA2_128s`
(FIPS 205, Algorithm 24) over bytes in program memory. Each definition names the FIPS 205
algorithm or member function it implements, as `SlhDsa.Spec` does.

A signature (7,856 bytes) and a message do not fit in a transaction, so they are written in chunks
into a buffer account, then verified from there.

| Tag | Instruction | Accounts | Data after the tag |
|---|---|---|---|
| 0 | Write  | buffer `[writable]`, authority `[signer]` | offset `u32` LE, bytes |
| 1 | Verify | buffer | `PK` (32), `|ctx|` (1), `ctx`, signature length `u16` LE, message length `u32` LE |

Buffer layout: magic `u32` @ 0 (zero until the first write), authority @ 8, payload @ 40. The
payload holds the signature, then the message. The first write claims the buffer for its signer.
Create the account (owned by this program) and write to it in one transaction so nobody else can
claim it in between.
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

/-- The program's errors, returned as custom program errors so clients can tell them from
runtime errors. The codes are part of the interface: do not renumber. -/
inductive SlhDsaError where
  | invalidSignature | writeOutOfBounds | wrongAuthority

@[inline] def SlhDsaError.err : SlhDsaError → UInt64
  | .invalidSignature => Err.custom 1 | .writeOutOfBounds => Err.custom 2
  | .wrongAuthority => Err.custom 3

/-! ### Buffer account -/

abbrev BUFFER_MAGIC : UInt32 := 0x534c4844 -- "SLHD"

svm_struct BufferHeader where
  | magic     : u32    @ 0
  | authority : pubkey @ 8

abbrev PAYLOAD_OFFSET : UInt64 := 40

/-! ### Scratch memory

One stack region the entrypoint allocates and passes down: a `stackAlloc` pointer may not escape
the function that allocated it. The first 86 bytes are the constant prefix of every tweakable
hash, `PK.seed ‖ toByte(0, 48) ‖ ADRSc` (FIPS 205, Section 11.2.1), so the compressed address
lives inside it and `F`, `H` and `T` hash it in place. -/

abbrev PREFIX_OFF : UInt64 := 0    -- 86 bytes: PK.seed (16), zeros (48), ADRSc (22)
abbrev ADRS_OFF   : UInt64 := 64   -- ADRSc, within the prefix
abbrev PREFIX_LEN : UInt64 := 86
abbrev HASH_OFF   : UInt64 := 88   -- 32 bytes: the last SHA-256 output
abbrev CUR_OFF    : UInt64 := 120  -- 16 bytes: the value being chained or climbed
abbrev NODE_OFF   : UInt64 := 136  -- 16 bytes: what the current layer signs, then its root
abbrev DIGEST_OFF : UInt64 := 152  -- 32 bytes: H_msg (30 used)
abbrev DIGITS_OFF : UInt64 := 184  -- 35 bytes: one WOTS+ digit per byte
abbrev INNER_OFF  : UInt64 := 224  -- 32 bytes: the inner SHA-256 of H_msg
abbrev ZEROS_OFF  : UInt64 := 256  -- 8 zero bytes: the pure framing byte, the MGF1 counter
abbrev SLICES_OFF : UInt64 := 264  -- 6 slice descriptors of 16 bytes for `sol_sha256`
abbrev ENDS_OFF   : UInt64 := 360  -- len · n = 560 bytes: WOTS+ chain ends, or k FORS roots
abbrev SCRATCH_LEN : UInt64 := ENDS_OFF + WOTS_SIG_BYTES

example : SCRATCH_LEN ≤ 4096 ∧ SLICES_OFF % 8 = 0 := by decide

/-! ### Byte helpers -/

/-- Store `x` at `ptr` on 4 bytes, big-endian. -/
@[inline] def storeBe32 (ptr : Ptr) (x : UInt64) : SolanaM Unit := do
  storeU8 ptr 0 (x >>> 24).toUInt8
  storeU8 ptr 1 (x >>> 16).toUInt8
  storeU8 ptr 2 (x >>> 8).toUInt8
  storeU8 ptr 3 x.toUInt8

/-- Store `x` at `ptr` on 8 bytes, big-endian. -/
@[inline] def storeBe64 (ptr : Ptr) (x : UInt64) : SolanaM Unit := do
  storeBe32 ptr (x >>> 32)
  storeBe32 (ptr + 4) x

/-- Copy one `n`-byte (16) value. -/
@[inline] def copy16 (dst src : Ptr) : SolanaM Unit := do
  storeU64 dst 0 (← loadU64 src 0)
  storeU64 dst 8 (← loadU64 src 8)

/-- Whether two `n`-byte values are equal. -/
@[inline] def eq16 (a b : Ptr) : SolanaM Bool := do
  let w0 := (← loadU64 a 0) == (← loadU64 b 0)
  let w1 := (← loadU64 a 8) == (← loadU64 b 8)
  pure (w0 && w1)

/-- The 2-byte big-endian number at `ptr`. Fixed widths keep every stack offset bounded, which
lean-svm requires of pointers into the stack. -/
@[inline] def loadBe16 (ptr : Ptr) : SolanaM UInt64 := do
  pure (((← loadU8 ptr 0).toUInt64 <<< 8) ||| (← loadU8 ptr 1).toUInt64)

/-- The 7-byte big-endian number at `ptr`. -/
@[inline] def loadBe56 (ptr : Ptr) : SolanaM UInt64 := do
  let high := (((← loadU8 ptr 0).toUInt64 <<< 16) ||| ((← loadU8 ptr 1).toUInt64 <<< 8)
    ||| (← loadU8 ptr 2).toUInt64)
  let low := (((← loadU8 ptr 3).toUInt64 <<< 24) ||| ((← loadU8 ptr 4).toUInt64 <<< 16)
    ||| ((← loadU8 ptr 5).toUInt64 <<< 8) ||| (← loadU8 ptr 6).toUInt64)
  pure ((high <<< 32) ||| low)

/-- Set slice descriptor `k` to `(ptr, len)`. -/
@[inline] def setSlice (scratch : Ptr) (k : UInt64) (ptr len : UInt64) : SolanaM Unit := do
  storeU64 (scratch + SLICES_OFF) (k * 16) ptr
  storeU64 (scratch + SLICES_OFF) (k * 16 + 8) len

/-- SHA-256 of the first `count` slices into the hash scratch. -/
@[inline] def hashSlices (scratch : Ptr) (count : UInt64) : SolanaM Unit := do
  let rc ← sha256 (scratch + SLICES_OFF) count (scratch + HASH_OFF)
  SolanaM.require (rc == 0) Err.invalidArgument

/-! ### Address member functions (FIPS 205, Table 3, compressed form) -/

@[inline] def setLayerAddress (scratch : Ptr) (l : UInt64) : SolanaM Unit :=
  storeU8 (scratch + ADRS_OFF) 0 l.toUInt8

@[inline] def setTreeAddress (scratch : Ptr) (t : UInt64) : SolanaM Unit :=
  storeBe64 (scratch + ADRS_OFF + 1) t

/-- Set the type and zero the 12 bytes after it. -/
@[inline] def setTypeAndClear (scratch : Ptr) (y : AdrsType) : SolanaM Unit := do
  storeU8 (scratch + ADRS_OFF) 9 y.code
  storeU32 (scratch + ADRS_OFF) 10 0
  storeU64 (scratch + ADRS_OFF) 14 0

@[inline] def setKeyPairAddress (scratch : Ptr) (i : UInt64) : SolanaM Unit :=
  storeBe32 (scratch + ADRS_OFF + 10) i

/-- `setChainAddress` and `setTreeHeight` write the same word. -/
@[inline] def setWord2 (scratch : Ptr) (i : UInt64) : SolanaM Unit :=
  storeBe32 (scratch + ADRS_OFF + 14) i

/-- `setHashAddress` and `setTreeIndex` write the same word. -/
@[inline] def setWord3 (scratch : Ptr) (i : UInt64) : SolanaM Unit :=
  storeBe32 (scratch + ADRS_OFF + 18) i

/-! ### Tweakable hashes (FIPS 205, Section 11.2.1)

`F`, `H` and `T_ℓ` are all `Trunc_n(SHA-256(PK.seed ‖ toByte(0, 48) ‖ ADRSc ‖ M))`. The prefix
is one slice in scratch; `M` is hashed where it lies. -/

/-- `out := Trunc_n(SHA-256(prefix ‖ x[0..xLen]))`: `F` (16 bytes) or `T_ℓ`. `out` may alias `x`. -/
@[noinline] def tweak1 (scratch out x xLen : Ptr) : SolanaM Unit := do
  setSlice scratch 1 x xLen
  hashSlices scratch 2
  copy16 out (scratch + HASH_OFF)

/-- `out := H(PK.seed, ADRS, left ‖ right)`, without copying the halves together. -/
@[noinline] def tweak2 (scratch out left right : Ptr) : SolanaM Unit := do
  setSlice scratch 1 left N64
  setSlice scratch 2 right N64
  hashSlices scratch 3
  copy16 out (scratch + HASH_OFF)

/-! ### Merkle climbs (the loops of Algorithms 11 and 17)

`cur` holds the leaf value on entry and the root on exit; `auth` holds the siblings, bottom first.
The tree index at height `j + 1` is `⌊start / 2^(j+1)⌋`, which is what the pseudocode's repeated
`getTreeIndex()/2` and `(getTreeIndex() − 1)/2` compute. -/

svm_for climb (scratch auth : Ptr) (start leafIndex height : UInt64) from j below height do
  setWord2 scratch (j + 1)
  setWord3 scratch (start >>> (j + 1))
  let cur := scratch + CUR_OFF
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
  let byte := (← loadU8 (scratch + NODE_OFF) b)
  storeU8 (scratch + DIGITS_OFF) (2 * b) (byte >>> 4)
  storeU8 (scratch + DIGITS_OFF) (2 * b + 1) (byte &&& 15)

/-- The checksum of Algorithm 8, lines 2 to 5: the sum of `w − 1 − digit` over the message digits. -/
def checksum (scratch : Ptr) (i acc : UInt64) : SolanaM UInt64 := do
  if _h : i < LEN1_64 then
    checksum scratch (i + 1) (acc + CHAIN_END - (← loadU8 (scratch + DIGITS_OFF) i).toUInt64)
  else pure acc
termination_by LEN1_64.toNat - i.toNat
decreasing_by exact LeanSVM.Loop.measure_dec ‹_›

/-- Copy each chain value of the signature into `ends` and chain it from its digit to the end
(Algorithm 8, lines 9 to 12). -/
svm_for chainAll (scratch sig : Ptr) from i below LEN64 do
  let slot := scratch + ENDS_OFF + i * N64
  copy16 slot (sig + i * N64)
  setWord2 scratch i
  chain scratch slot (← loadU8 (scratch + DIGITS_OFF) i).toUInt64

/-- Algorithm 8, `wots_pkFromSig`: the WOTS+ public key the signature `sig` of the node reaches,
written to `cur`. The address holds the layer, tree and key pair on entry. -/
@[noinline] def wotsPkFromSig (scratch sig keypair : Ptr) : SolanaM Unit := do
  messageDigits scratch 0
  -- `csum << 4`, then its three nibbles: the top 12 bits of the two-byte `toByte(csum, 2)`
  let csum ← checksum scratch 0 0
  storeU8 (scratch + DIGITS_OFF) LEN1_64 (csum >>> 8 &&& 15).toUInt8
  storeU8 (scratch + DIGITS_OFF) (LEN1_64 + 1) (csum >>> 4 &&& 15).toUInt8
  storeU8 (scratch + DIGITS_OFF) (LEN1_64 + 2) (csum &&& 15).toUInt8
  chainAll scratch sig 0
  setTypeAndClear scratch .wotsPk
  setKeyPairAddress scratch keypair
  tweak1 scratch (scratch + CUR_OFF) (scratch + ENDS_OFF) WOTS_SIG_BYTES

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
  copy16 (scratch + NODE_OFF) (scratch + CUR_OFF)

/-- Algorithm 13, `ht_verify`, lines 1 to 14: one XMSS layer per step, the bottom one at the
leaf `idxLeaf`, each one above at the leaf the tree index below it gives. -/
svm_for htLayers (scratch sigHt : Ptr) (idxTree idxLeaf : UInt64) from j below D64 do
  let leaf := if j == 0 then idxLeaf else (idxTree >>> ((j - 1) * HP64)) &&& ((1 <<< HP64) - 1)
  xmssPkFromSig scratch (sigHt + j * XMSS_BYTES) j (idxTree >>> (j * HP64)) leaf

/-! ### FORS (FIPS 205, Section 8) -/

/-- Algorithm 4 for FORS: index `i` (12 bits, most significant first) of `md`. -/
@[inline] def forsIndex (scratch : Ptr) (i : UInt64) : SolanaM UInt64 := do
  let bit := i * A64
  let md := scratch + DIGEST_OFF + (bit >>> 3)
  let w := ((← loadU8 md 0).toUInt64 <<< 8) ||| (← loadU8 md 1).toUInt64
  pure ((w >>> (16 - (bit &&& 7) - A64)) &&& ((1 <<< A64) - 1))

/-- Algorithm 17, lines 2 to 20: the root of each FORS tree, written to `ends[i]`. The address
holds the tree and key pair on entry. -/
svm_for forsRoots (scratch sigFors : Ptr) from i below K64 do
  let index ← forsIndex scratch i
  let start := (i <<< A64) + index
  let tree := sigFors + i * FORS_TREE_BYTES
  setWord2 scratch 0
  setWord3 scratch start
  tweak1 scratch (scratch + CUR_OFF) tree N64
  climb scratch (tree + N64) start index A64 0
  copy16 (scratch + ENDS_OFF + i * N64) (scratch + CUR_OFF)

/-! ### SLH-DSA (FIPS 205, Algorithms 20 and 24) -/

/-- `H_msg(R, PK.seed, PK.root, M')` with `M' = 0 ‖ |ctx| ‖ ctx ‖ M` (Algorithm 24, line 4, and
Section 11.2.1), into the digest scratch. `ctx` points at the length byte, followed by the context.
MGF1 needs one block: `m = 30 ≤ 32`. -/
@[inline] def hMsg (scratch R pk ctx msg msgLen : Ptr) : SolanaM Unit := do
  let ctxLen := (← loadU8 ctx 0).toUInt64
  setSlice scratch 0 R N64
  setSlice scratch 1 pk PK64
  setSlice scratch 2 (scratch + ZEROS_OFF) 1
  setSlice scratch 3 ctx (1 + ctxLen)
  setSlice scratch 4 msg msgLen
  hashSlices scratch 5
  copy16 (scratch + INNER_OFF) (scratch + HASH_OFF)
  copy16 (scratch + INNER_OFF + 16) (scratch + HASH_OFF + 16)
  setSlice scratch 1 pk N64
  setSlice scratch 2 (scratch + INNER_OFF) 32
  setSlice scratch 3 (scratch + ZEROS_OFF) 4
  hashSlices scratch 4
  copy16 (scratch + DIGEST_OFF) (scratch + HASH_OFF)
  copy16 (scratch + DIGEST_OFF + 16) (scratch + HASH_OFF + 16)

/-- Algorithm 24, `slh_verify(M, SIG, ctx, PK)`, for a signature of the right length (the caller
checks it); fails with `invalidSignature` if the signature is not valid. -/
def verify (scratch pk ctx msg msgLen sig : Ptr) : SolanaM Unit := do
  -- zero the hash prefix padding and the zero bytes, and copy `PK.seed` in
  forU8Zero scratch
  copy16 (scratch + PREFIX_OFF) pk
  hMsg scratch sig pk ctx msg msgLen
  -- Algorithm 20, lines 9 to 13: `md`, then the tree and leaf indices
  let d := scratch + DIGEST_OFF
  let idxTree := (← loadBe56 (d + MD_BYTES)) &&& ((1 <<< TREE_BITS) - 1)
  let idxLeaf := (← loadBe16 (d + MD_BYTES + 7)) &&& ((1 <<< HP64) - 1)
  -- every tweakable hash from here on starts with the prefix slice
  setSlice scratch 0 (scratch + PREFIX_OFF) PREFIX_LEN
  -- Algorithm 20, lines 14 to 17, and Algorithm 17, lines 21 to 24: the FORS public key
  setLayerAddress scratch 0
  setTreeAddress scratch idxTree
  setTypeAndClear scratch .forsTree
  setKeyPairAddress scratch idxLeaf
  forsRoots scratch (sig + N64) 0
  setTypeAndClear scratch .forsRoots
  setKeyPairAddress scratch idxLeaf
  tweak1 scratch (scratch + NODE_OFF) (scratch + ENDS_OFF) ROOTS_BYTES
  -- Algorithm 13: the hypertree, then compare with `PK.root`
  htLayers scratch (sig + HT_OFFSET) idxTree idxLeaf 0
  SolanaM.require (← eq16 (scratch + NODE_OFF) (pk + N64)) SlhDsaError.invalidSignature.err
where
  /-- Zero bytes 16 to 64 of the prefix and the zero bytes: the stack is not cleared for us. -/
  forU8Zero (scratch : Ptr) : SolanaM Unit := do
    storeU64 scratch 16 0
    storeU64 scratch 24 0
    storeU64 scratch 32 0
    storeU64 scratch 40 0
    storeU64 scratch 48 0
    storeU64 scratch 56 0
    storeU64 scratch ZEROS_OFF 0

/-! ### Instructions -/

/-- `Write`: copy `bytes` into the payload at `offset`, claiming the buffer on first use. -/
def processWrite (input : Ptr) : SolanaM Unit := do
  let (buffer, authority, ix, programId) ← Input.parse2 input
  SolanaM.require (← AccountView.isWritable buffer) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr buffer) programId) Err.illegalOwner
  let dataLen ← AccountView.dataLen buffer
  SolanaM.require (dataLen >= PAYLOAD_OFFSET) Err.invalidAccountData
  SolanaM.require (ix.len >= 5) Err.invalidInstructionData
  let offset := (← loadU32 ix.ptr 1).toUInt64
  let len := ix.len - 5
  let room := dataLen - PAYLOAD_OFFSET
  SolanaM.require (offset <= room && len <= room - offset) SlhDsaError.writeOutOfBounds.err
  let header := AccountView.dataPtr buffer
  let magic ← BufferHeader.get_magic header
  if magic == 0 then
    BufferHeader.set_magic header BUFFER_MAGIC
    BufferHeader.copy_authority header (AccountView.keyPtr authority)
  else
    SolanaM.require (magic == BUFFER_MAGIC) Err.invalidAccountData
    BufferHeader.require_authority header (AccountView.keyPtr authority)
      SlhDsaError.wrongAuthority.err
  memcpy (header + PAYLOAD_OFFSET + offset) (ix.ptr + 5) len

/-- `Verify`: succeed only if the buffer's payload holds a valid signature, then the message. -/
def processVerify (input : Ptr) : SolanaM Unit := do
  let (buffer, ix, programId) ← Input.parse1 input
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr buffer) programId) Err.illegalOwner
  let dataLen ← AccountView.dataLen buffer
  SolanaM.require (dataLen >= PAYLOAD_OFFSET) Err.invalidAccountData
  let header := AccountView.dataPtr buffer
  SolanaM.require ((← BufferHeader.get_magic header) == BUFFER_MAGIC) Err.uninitializedAccount
  -- [tag][PK][|ctx|][ctx][signature length u16][message length u32]
  SolanaM.require (ix.len >= 1 + PK64 + 1) Err.invalidInstructionData
  let pk := ix.ptr + 1
  let ctx := pk + PK64
  let ctxLen := (← loadU8 ctx 0).toUInt64
  SolanaM.require (ix.len == 1 + PK64 + 1 + ctxLen + 6) Err.invalidInstructionData
  let sigLen := (← loadU16 (ctx + 1 + ctxLen) 0).toUInt64
  let msgLen := (← loadU32 (ctx + 1 + ctxLen) 2).toUInt64
  SolanaM.require (sigLen + msgLen <= dataLen - PAYLOAD_OFFSET) Err.invalidInstructionData
  -- Algorithm 20, lines 1 to 3: a signature of the wrong length is invalid
  SolanaM.require (sigLen == SIG64) SlhDsaError.invalidSignature.err
  let sig := header + PAYLOAD_OFFSET
  let scratch ← stackAlloc SCRATCH_LEN
  verify scratch pk ctx (sig + SIG64) msgLen sig

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (_, ix, _) ← Input.parse1 input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let tag ← loadU8 ix.ptr 0
  if tag == 0 then processWrite input
  else if tag == 1 then processVerify input
  else SolanaM.fail Err.invalidInstructionData

end SlhDsaProgram
