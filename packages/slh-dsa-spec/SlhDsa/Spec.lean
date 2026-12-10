import LeanSVM.Sha256
import SlhDsa.Params

/-!
# SLH-DSA signature verification (FIPS 205)

The verification algorithms of FIPS 205, transcribed one by one over byte lists, for the
SHA2 parameter sets of security category 1. Each definition names the algorithm it follows.
`source-notes/fips-205.md` records the exact sections and every place this transcription
departs from the pseudocode in form.

SHA-256 is `LeanSVM.Sha256.hash`, the function lean-svm uses to model Solana's `sol_sha256`
syscall, so the on-chain program can be proved against this file with one hash definition.
-/

namespace SlhDsa

abbrev Bytes := List UInt8

def sha256 (x : Bytes) : Bytes := LeanSVM.Sha256.hash x

/-! ### Data conversions (FIPS 205, Section 4.4) -/

/-- Algorithm 3, `toByte(x, n)`: `x` on `n` bytes, big-endian. -/
def toByte (x n : Nat) : Bytes :=
  (List.range n).reverse.map fun i => (x / 256 ^ i).toUInt8

/-- Algorithm 2, `toInt(X, n)`: the number a byte string encodes, big-endian. -/
def toInt (X : Bytes) : Nat := X.foldl (fun total byte => 256 * total + byte.toNat) 0

/-- Algorithm 4, `base_2b(X, b, out_len)`: the first `out_len` `b`-bit fields of `X`, most
significant first. The pseudocode consumes `X` byte by byte; reading the fields off `toInt X`
gives the same digits whenever `out_len · b ≤ 8 |X|`, which holds at every call below. -/
def base2b (X : Bytes) (b outLen : Nat) : List Nat :=
  (List.range outLen).map fun i => toInt X / 2 ^ (8 * X.length - b * (i + 1)) % 2 ^ b

/-- `X` cut into pieces of `size` bytes (the `getSK`, `getAUTH`, `getWOTSSig` accessors). `fuel`
bounds the recursion: each step removes `size ≥ 1` bytes, so `|X|` steps suffice. -/
def chunksAux (size : Nat) : (fuel : Nat) → Bytes → List Bytes
  | 0, _ => []
  | _, [] => []
  | fuel + 1, X => X.take size :: chunksAux size fuel (X.drop size)

def chunks (X : Bytes) (size : Nat) : List Bytes :=
  if size = 0 then [X] else chunksAux size X.length X

/-! ### Addresses (FIPS 205, Section 4.2) -/

/-- Address types (FIPS 205, Section 4.2). -/
def WOTS_HASH : Nat := 0
def WOTS_PK : Nat := 1
def TREE : Nat := 2
def FORS_TREE : Nat := 3
def FORS_ROOTS : Nat := 4

/-- The 32-byte `ADRS`, by field. `word2` is the chain address or tree height, `word3` the hash
address or tree index, depending on the type (FIPS 205, Section 4.2 and Table 3). -/
structure Adrs where
  layer : Nat := 0
  tree : Nat := 0
  type : Nat := 0
  keypair : Nat := 0
  word2 : Nat := 0
  word3 : Nat := 0

/-- `ADRS.setTypeAndClear(Y)` (Table 1): set the type and zero the three words after it. -/
def Adrs.setTypeAndClear (adrs : Adrs) (type : Nat) : Adrs :=
  { adrs with type, keypair := 0, word2 := 0, word3 := 0 }

/-- The 22-byte compressed address `ADRSc = ADRS[3] ‖ ADRS[8:16] ‖ ADRS[19] ‖ ADRS[20:32]`
(FIPS 205, Section 11.2): the low byte of the layer, the low 8 bytes of the 12-byte tree
address, the low byte of the type, then the three words. -/
def Adrs.compress (adrs : Adrs) : Bytes :=
  toByte adrs.layer 1 ++ toByte adrs.tree 8 ++ toByte adrs.type 1 ++ toByte adrs.keypair 4 ++
    toByte adrs.word2 4 ++ toByte adrs.word3 4

/-! ### Hash functions (FIPS 205, Section 11.2.1: SHA2, security category 1) -/

/-- `F`, `H` and `T_ℓ` for category 1 are all
`Trunc_n(SHA-256(PK.seed ‖ toByte(0, 64 − n) ‖ ADRSc ‖ M))`; they differ only in the length of `M`. -/
def thash (p : Params) (seed : Bytes) (adrs : Adrs) (M : Bytes) : Bytes :=
  (sha256 (seed ++ toByte 0 (64 - p.n) ++ adrs.compress ++ M)).take p.n

/-- MGF1 with SHA-256 (RFC 8017, Appendix B.2.1), which `H_msg` uses. -/
def mgf1 (seed : Bytes) (maskLen : Nat) : Bytes :=
  ((List.range ((maskLen + 31) / 32)).flatMap fun counter => sha256 (seed ++ toByte counter 4)).take
    maskLen

/-- `H_msg(R, PK.seed, PK.root, M) = MGF1-SHA-256(R ‖ PK.seed ‖ SHA-256(R ‖ PK.seed ‖ PK.root ‖ M), m)`. -/
def hMsg (p : Params) (R seed root M : Bytes) : Bytes :=
  mgf1 (R ++ seed ++ sha256 (R ++ seed ++ root ++ M)) p.m

/-! ### Merkle climbs -/

/-- One step up an authentication path (the loop bodies of Algorithms 11 and 17): set the height
to `j + 1`, halve the tree index, and hash `node` with its sibling in the order bit `j` of the
leaf index gives. Halving the index is `getTreeIndex()/2` or `(getTreeIndex() − 1)/2` in the
pseudocode; both are `⌊index / 2⌋`. -/
def climbStep (p : Params) (seed : Bytes) (leafIndex : Nat) (state : Adrs × Bytes)
    (step : Bytes × Nat) : Adrs × Bytes :=
  let (adrs, node) := state
  let (sibling, j) := step
  let adrs := { adrs with word2 := j + 1, word3 := adrs.word3 / 2 }
  if leafIndex / 2 ^ j % 2 = 0 then (adrs, thash p seed adrs (node ++ sibling))
  else (adrs, thash p seed adrs (sibling ++ node))

/-- The root reached from leaf `node` at `leafIndex`, with the tree index already set in `adrs`. -/
def climb (p : Params) (seed : Bytes) (adrs : Adrs) (leafIndex : Nat) (node : Bytes)
    (auth : List Bytes) : Bytes :=
  (auth.zipIdx.foldl (climbStep p seed leafIndex) (adrs, node)).2

/-! ### WOTS+ (FIPS 205, Section 5) -/

/-- Algorithm 5, `chain(X, i, s, PK.seed, ADRS)`: apply `F` `s` times from position `i`. -/
def chain (p : Params) (X : Bytes) (i s : Nat) (seed : Bytes) (adrs : Adrs) : Bytes :=
  (List.range' i s).foldl (fun tmp j => thash p seed { adrs with word3 := j } tmp) X

/-- The `len` digits WOTS+ signs for `M`: `len1` message digits then `len2` checksum digits
(Algorithm 8, lines 1 to 7). -/
def wotsDigits (p : Params) (M : Bytes) : List Nat :=
  let msg := base2b M p.lgw p.len1
  let csum := (msg.map fun digit => p.w - 1 - digit).sum
  let csum := csum * 2 ^ ((8 - p.len2 * p.lgw % 8) % 8)
  msg ++ base2b (toByte csum ((p.len2 * p.lgw + 7) / 8)) p.lgw p.len2

/-- Algorithm 8, `wots_pkFromSig(sig, M, PK.seed, ADRS)`. -/
def wotsPkFromSig (p : Params) (sig M seed : Bytes) (adrs : Adrs) : Bytes :=
  let msg := wotsDigits p M
  let tmp := (chunks sig p.n).zipIdx.map fun (value, i) =>
    let digit := msg.getD i 0
    chain p value digit (p.w - 1 - digit) seed { adrs with word2 := i }
  let pkAdrs := { adrs.setTypeAndClear WOTS_PK with keypair := adrs.keypair }
  thash p seed pkAdrs tmp.flatten

/-! ### XMSS and the hypertree (FIPS 205, Sections 6 and 7) -/

/-- Algorithm 11, `xmss_pkFromSig(idx, SIG_XMSS, M, PK.seed, ADRS)`. -/
def xmssPkFromSig (p : Params) (idx : Nat) (sigXmss M seed : Bytes) (adrs : Adrs) : Bytes :=
  let adrs := { adrs.setTypeAndClear WOTS_HASH with keypair := idx }
  let node := wotsPkFromSig p (sigXmss.take (p.len * p.n)) M seed adrs
  let adrs := { adrs.setTypeAndClear TREE with word3 := idx }
  climb p seed adrs idx node (chunks (sigXmss.drop (p.len * p.n)) p.n)

/-- One layer of Algorithm 13 above the bottom: move to the parent tree, then verify. -/
def htLayer (p : Params) (seed : Bytes) (state : Bytes × Nat) (step : Bytes × Nat) : Bytes × Nat :=
  let (node, idxTree) := state
  let (sigXmss, j) := step
  let idxLeaf := idxTree % 2 ^ p.hp
  let idxTree := idxTree / 2 ^ p.hp
  (xmssPkFromSig p idxLeaf sigXmss node seed { layer := j + 1, tree := idxTree }, idxTree)

/-- Algorithm 13, `ht_verify(M, SIG_HT, PK.seed, idx_tree, idx_leaf, PK.root)`. -/
def htVerify (p : Params) (M sigHt seed : Bytes) (idxTree idxLeaf : Nat) (root : Bytes) : Bool :=
  let xmssSigs := chunks sigHt ((p.hp + p.len) * p.n)
  let node := xmssPkFromSig p idxLeaf (xmssSigs.headD []) M seed { tree := idxTree }
  let (node, _) := (xmssSigs.drop 1).zipIdx.foldl (htLayer p seed) (node, idxTree)
  node == root

/-! ### FORS (FIPS 205, Section 8) -/

/-- Algorithm 17, `fors_pkFromSig(SIG_FORS, md, PK.seed, ADRS)`. -/
def forsPkFromSig (p : Params) (sigFors md seed : Bytes) (adrs : Adrs) : Bytes :=
  let indices := base2b md p.a p.k
  let roots := (chunks sigFors ((p.a + 1) * p.n)).zipIdx.map fun (tree, i) =>
    let index := indices.getD i 0
    let adrs := { adrs with word2 := 0, word3 := i * 2 ^ p.a + index }
    let leaf := thash p seed adrs (tree.take p.n)
    climb p seed adrs index leaf (chunks (tree.drop p.n) p.n)
  let pkAdrs := { adrs.setTypeAndClear FORS_ROOTS with keypair := adrs.keypair }
  thash p seed pkAdrs roots.flatten

/-! ### SLH-DSA (FIPS 205, Sections 9 and 10) -/

/-- Algorithm 20, `slh_verify_internal(M, SIG, PK)`. Also refuses a public key of the wrong
length, which the pseudocode takes as given. -/
def verifyInternal (p : Params) (M SIG PK : Bytes) : Bool :=
  if SIG.length ≠ p.sigBytes ∨ PK.length ≠ p.pkBytes then false else
    let seed := PK.take p.n
    let root := PK.drop p.n
    let R := SIG.take p.n
    let sigFors := (SIG.drop p.n).take (p.k * (1 + p.a) * p.n)
    let sigHt := SIG.drop ((1 + p.k * (1 + p.a)) * p.n)
    let digest := hMsg p R seed root M
    let mdBytes := (p.k * p.a + 7) / 8
    let treeBytes := (p.h - p.hp + 7) / 8
    let leafBytes := (p.hp + 7) / 8
    let md := digest.take mdBytes
    let idxTree := toInt ((digest.drop mdBytes).take treeBytes) % 2 ^ (p.h - p.hp)
    let idxLeaf := toInt ((digest.drop (mdBytes + treeBytes)).take leafBytes) % 2 ^ p.hp
    let adrs : Adrs := { tree := idxTree, type := FORS_TREE, keypair := idxLeaf }
    let pkFors := forsPkFromSig p sigFors md seed adrs
    htVerify p pkFors sigHt seed idxTree idxLeaf root

/-- Algorithm 24, `slh_verify(M, SIG, ctx, PK)`: pure SLH-DSA, the interface applications use.
The message is framed as `toByte(0, 1) ‖ toByte(|ctx|, 1) ‖ ctx ‖ M`. -/
def verify (p : Params) (M SIG ctx PK : Bytes) : Bool :=
  if ctx.length > 255 then false
  else verifyInternal p (toByte 0 1 ++ toByte ctx.length 1 ++ ctx ++ M) SIG PK

end SlhDsa
