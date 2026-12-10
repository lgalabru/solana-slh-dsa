import SlhDsaProof.Bytes
import SlhDsaProof.Store

/-!
# Big-endian loads

`loadBe16` and `loadBe56` assemble bytes with shifts and ORs; as numbers they are `toInt` of the
bytes they read. Each OR joins a value with one whose bits all lie below it, which is addition
(`Nat.shiftLeft_add_eq_or_of_lt`).
-/

open LeanSVM SlhDsa

namespace SlhDsaProof

theorem byte_or (a b k : Nat) (hb : b < 2 ^ k) : a <<< k ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]

theorem or_shl (x y i j : Nat) : x <<< (i + j) ||| y <<< j = (x <<< i ||| y) <<< j := by
  rw [Nat.shiftLeft_or_distrib, Nat.shiftLeft_add]

theorem u8_toUInt64 (b : UInt8) : b.toUInt64.toNat = b.toNat := by simp

theorem shl_small (b : UInt8) (k : UInt64) (hk : k.toNat < 64) (h : b.toNat * 2 ^ k.toNat < 2 ^ 64) :
    (b.toUInt64 <<< k).toNat = b.toNat <<< k.toNat := by
  rw [UInt64.toNat_shiftLeft, u8_toUInt64, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

theorem be2 (x y : UInt8) : ((x.toUInt64 <<< 8) ||| y.toUInt64).toNat = toInt [x, y] := by
  have hx := x.toNat_lt; have hy := y.toNat_lt
  rw [UInt64.toNat_or, shl_small _ 8 (by decide) (by simp; omega), u8_toUInt64,
    show (8 : UInt64).toNat = 8 from rfl, byte_or _ _ 8 (by simpa using hy)]
  simp [toInt_cons, toInt_nil]

theorem loadBe16_run (s : SvmState) (p : UInt64) :
    ∃ v : UInt64, loadBe16 p s = .ok v s ∧ v.toNat = toInt (s.readBytes p 2) := by
  refine ⟨_, rfl, ?_⟩
  simp only [UInt64.add_zero, SvmState.readBytes]
  exact be2 _ _

theorem be3 (x y z : UInt8) :
    (((x.toUInt64 <<< 16) ||| (y.toUInt64 <<< 8)) ||| z.toUInt64).toNat = toInt [x, y, z] := by
  have hx := x.toNat_lt; have hy := y.toNat_lt; have hz := z.toNat_lt
  rw [UInt64.toNat_or, UInt64.toNat_or, shl_small _ 16 (by decide) (by simp; omega),
    shl_small _ 8 (by decide) (by simp; omega), u8_toUInt64,
    show (16 : UInt64).toNat = 8 + 8 from rfl, show (8 : UInt64).toNat = 8 from rfl, or_shl,
    byte_or _ _ 8 (by simpa using hz), byte_or _ _ 8 (by simpa using hy)]
  simp [toInt_cons, toInt_nil]; omega

theorem be4 (w x y z : UInt8) :
    ((((w.toUInt64 <<< 24) ||| (x.toUInt64 <<< 16)) ||| (y.toUInt64 <<< 8)) ||| z.toUInt64).toNat =
      toInt [w, x, y, z] := by
  have hw := w.toNat_lt; have hx := x.toNat_lt; have hy := y.toNat_lt; have hz := z.toNat_lt
  rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or, shl_small _ 24 (by decide) (by simp; omega),
    shl_small _ 16 (by decide) (by simp; omega), shl_small _ 8 (by decide) (by simp; omega),
    u8_toUInt64, show (24 : UInt64).toNat = 8 + 16 from rfl, show (16 : UInt64).toNat = 16 from rfl,
    or_shl, show (16 : Nat) = 8 + 8 from rfl, show (8 : UInt64).toNat = 8 from rfl, or_shl,
    byte_or _ _ 8 (by simpa using hz), byte_or _ _ 8 (by simpa using hy),
    byte_or _ _ 8 (by simpa using hx)]
  simp [toInt_cons, toInt_nil]; omega

theorem loadBe56_run (s : SvmState) (p : UInt64) :
    ∃ v : UInt64, loadBe56 p s = .ok v s ∧ v.toNat = toInt (s.readBytes p 7) := by
  refine ⟨_, rfl, ?_⟩
  simp only [UInt64.add_zero, SvmState.readBytes, UInt64.add_assoc, UInt64.reduceAdd]
  generalize s.readU8 p = a
  generalize s.readU8 (p + 1) = b
  generalize s.readU8 (p + 2) = c
  generalize s.readU8 (p + 3) = d
  generalize s.readU8 (p + 4) = e
  generalize s.readU8 (p + 5) = f
  generalize s.readU8 (p + 6) = g
  have hH := be3 a b c
  have hL := be4 d e f g
  have hHlt : toInt [a, b, c] < 2 ^ 24 := by have := toInt_lt [a, b, c]; simpa using this
  have hLlt : toInt [d, e, f, g] < 2 ^ 32 := by have := toInt_lt [d, e, f, g]; simpa using this
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (32 : UInt64).toNat % 64 = 32 from rfl, hH, hL,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq,
    byte_or _ _ 32 hLlt, show [a, b, c, d, e, f, g] = [a, b, c] ++ [d, e, f, g] from rfl,
    toInt_append]
  simp

end SlhDsaProof
