/-!
# SLH-DSA parameter sets

The parameters of FIPS 205 (Section 11, Table 2) for the two sets this project implements, and the
lengths FIPS 205 derives from them (Section 5, equations 5.1 to 5.4). Both sets are security
category 1 and use only SHA-256 (Section 11.2.1). The `example`s pin each derived length to the
value FIPS 205 tabulates, so a wrong parameter fails the build.
-/

namespace SlhDsa

/-- An SLH-DSA parameter set (FIPS 205, Table 2). `hp` is FIPS 205's `h'`, the height of one
XMSS tree; `lgw` is `lg_w`. -/
structure Params where
  name : String
  n : Nat
  h : Nat
  d : Nat
  hp : Nat
  a : Nat
  k : Nat
  lgw : Nat
  m : Nat

namespace Params

variable (p : Params)

/-- Equation 5.1: the Winternitz parameter `w = 2^lg_w`. -/
def w : Nat := 2 ^ p.lgw
/-- Equation 5.2: `len1 = ⌈8n / lg_w⌉`. -/
def len1 : Nat := (8 * p.n + p.lgw - 1) / p.lgw
/-- Equation 5.3: `len2 = ⌊log2(len1 · (w − 1)) / lg_w⌋ + 1` (computed by Algorithm 1). -/
def len2 : Nat := Nat.log2 (p.len1 * (p.w - 1)) / p.lgw + 1
/-- Equation 5.4: `len = len1 + len2`, the chains of a WOTS+ key. -/
def len : Nat := p.len1 + p.len2
/-- Bytes of a public key: `PK.seed ‖ PK.root`. -/
def pkBytes : Nat := 2 * p.n
/-- Bytes of a signature (Table 2): `R`, the FORS signature, then `d` XMSS signatures. -/
def sigBytes : Nat := (1 + p.k * (1 + p.a) + p.h + p.d * p.len) * p.n

end Params

/-- SLH-DSA-SHA2-128s (FIPS 205, Table 2). -/
def SHA2_128s : Params :=
  { name := "SLH-DSA-SHA2-128s", n := 16, h := 63, d := 7, hp := 9, a := 12, k := 14, lgw := 4,
    m := 30 }

/-- SLH-DSA-SHA2-128f (FIPS 205, Table 2). -/
def SHA2_128f : Params :=
  { name := "SLH-DSA-SHA2-128f", n := 16, h := 66, d := 22, hp := 3, a := 6, k := 33, lgw := 4,
    m := 34 }

/-- The parameter set with this FIPS 205 name, if implemented. -/
def Params.ofName? : String → Option Params
  | "SLH-DSA-SHA2-128s" => some SHA2_128s
  | "SLH-DSA-SHA2-128f" => some SHA2_128f
  | _ => none

example : SHA2_128s.len = 35 ∧ SHA2_128s.pkBytes = 32 ∧ SHA2_128s.sigBytes = 7856 := by decide
example : SHA2_128f.len = 35 ∧ SHA2_128f.pkBytes = 32 ∧ SHA2_128f.sigBytes = 17088 := by decide

end SlhDsa
