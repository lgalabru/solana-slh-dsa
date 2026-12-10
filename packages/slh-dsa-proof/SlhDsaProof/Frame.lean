import SlhDsaProof.Memory
import SlhDsa.Spec

/-!
# Frames: which bytes a step changes

Every function of the verifier writes only inside its scratch region, so its effect is stated
as the bytes it leaves (a frame) plus the bytes it writes. `Changes S W s s'` says that `s'`
differs from `s` at most at the scratch offsets in `W`; everything outside the scratch, and every
offset outside `W`, keeps its byte. Frames compose (`Changes.trans`) and widen (`Changes.mono`).

The stores the verifier makes (`storeU8`, `storeBe32`, `storeBe64`, zero words) are restated as
"these bytes now read as `v`, nothing else changed".
-/

open LeanSVM LeanSVM.Verify SlhDsa

namespace SlhDsaProof

/-- Bytes of the verifier's scratch region. -/
abbrev SCRATCH : Nat := 920

/-- `s'` differs from `s` at most at the scratch offsets in `W`. -/
def Changes (S : UInt64) (W : Nat → Prop) (s s' : SvmState) : Prop :=
  ∀ y : UInt64, (∀ k, k < SCRATCH → y.toNat = S.toNat + k → ¬ W k) → s'.mem y = s.mem y

theorem Changes.refl (S : UInt64) (W : Nat → Prop) (s : SvmState) : Changes S W s s :=
  fun _ _ => rfl

theorem Changes.trans {S : UInt64} {W1 W2 : Nat → Prop} {s1 s2 s3 : SvmState}
    (h12 : Changes S W1 s1 s2) (h23 : Changes S W2 s2 s3) :
    Changes S (fun k => W1 k ∨ W2 k) s1 s3 := by
  intro y hy
  rw [h23 y (fun k hk he hw => hy k hk he (Or.inr hw)), h12 y (fun k hk he hw => hy k hk he (Or.inl hw))]

theorem Changes.mono {S : UInt64} {W1 W2 : Nat → Prop} {s s' : SvmState}
    (h : Changes S W1 s s') (hw : ∀ k, W1 k → W2 k) : Changes S W2 s s' :=
  fun y hy => h y (fun k hk he h1 => hy k hk he (hw k h1))

/-- A read of bytes that no step changed, inside the scratch. -/
theorem Changes.readBytes_scratch {S : UInt64} {W : Nat → Prop} {s s' : SvmState}
    (h : Changes S W s s') (hS : S.toNat + SCRATCH < 2 ^ 64) {a n : Nat} (han : a + n ≤ SCRATCH)
    (hw : ∀ k, a ≤ k → k < a + n → ¬ W k) :
    s'.readBytes (S + a.toUInt64) n = s.readBytes (S + a.toUInt64) n := by
  have ha : (S + a.toUInt64).toNat = S.toNat + a := by
    rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
  apply readBytes_congr (by omega)
  intro y h1 h2
  apply h y
  intro k hk he hwk
  exact hw k (by omega) (by omega) hwk

/-- A read of bytes outside the scratch. -/
theorem Changes.readBytes_outside {S : UInt64} {W : Nat → Prop} {s s' : SvmState}
    (h : Changes S W s s') {a : UInt64} {n : Nat} (hnw : a.toNat + n ≤ 2 ^ 64)
    (hout : a.toNat + n ≤ S.toNat ∨ S.toNat + SCRATCH ≤ a.toNat) :
    s'.readBytes a n = s.readBytes a n := by
  apply readBytes_congr hnw
  intro y h1 h2
  apply h y
  intro k hk he _
  omega

/-- A word read of bytes that no step changed. -/
theorem Changes.readU64_scratch {S : UInt64} {W : Nat → Prop} {s s' : SvmState}
    (h : Changes S W s s') (hS : S.toNat + SCRATCH < 2 ^ 64) {a : Nat} (ha8 : a + 8 ≤ SCRATCH)
    (hw : ∀ k, a ≤ k → k < a + 8 → ¬ W k) :
    s'.readU64 (S + a.toUInt64) = s.readU64 (S + a.toUInt64) := by
  have ha : (S + a.toUInt64).toNat = S.toNat + a := by
    rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
  apply readU64_congr (by omega)
  intro y h1 h2
  apply h y
  intro k hk he hwk
  exact hw k (by omega) (by omega) hwk

/-- `readBytes_scratch` with the offset as the program writes it, a `UInt64`. -/
theorem Changes.readBytes_off {S : UInt64} {W : Nat → Prop} {s s' : SvmState}
    (h : Changes S W s s') (hS : S.toNat + SCRATCH < 2 ^ 64) {o : UInt64} {n : Nat}
    (hon : o.toNat + n ≤ SCRATCH) (hw : ∀ k, o.toNat ≤ k → k < o.toNat + n → ¬ W k) :
    s'.readBytes (S + o) n = s.readBytes (S + o) n := by
  have := h.readBytes_scratch hS (a := o.toNat) (n := n) hon hw
  rwa [show S + o.toNat.toUInt64 = S + o by simp [Nat.toUInt64]] at this

/-! ### Bytes -/

theorem readBytes_length (s : SvmState) (a : UInt64) (n : Nat) :
    (s.readBytes a n).length = n := by
  induction n generalizing a <;> simp [SvmState.readBytes, *]

/-- Dropping the first `m` of `n` bytes read at `a`. -/
theorem readBytes_drop (s : SvmState) (a : UInt64) {m n : Nat} (h : m ≤ n) :
    (s.readBytes a n).drop m = s.readBytes (a + m.toUInt64) (n - m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [readBytes_add, List.drop_left' (readBytes_length _ _ _)]
  congr 1; omega

/-- `(x >>> k).toUInt8` is byte `k / 8` of `x`, counted from the low end. -/
theorem u64_shr_toUInt8 (x k : UInt64) (hk : k.toNat < 64) :
    (x >>> k).toUInt8 = (x.toNat / 2 ^ k.toNat).toUInt8 := by
  apply UInt8.toNat_inj.mp
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hk]

theorem toByte_length (x n : Nat) : (toByte x n).length = n := by
  simp [toByte]

/-- `toByte x 4` as the four bytes `storeBe32` writes. -/
theorem toByte_four (x : UInt64) :
    toByte x.toNat 4 = [(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8] := by
  simp [toByte, u64_shr_toUInt8, List.range_succ]

/-- `toByte x 8` as the eight bytes `storeBe64` writes. -/
theorem toByte_eight (x : UInt64) :
    toByte x.toNat 8 = [(x >>> 56).toUInt8, (x >>> 48).toUInt8, (x >>> 40).toUInt8,
      (x >>> 32).toUInt8, (x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8,
      x.toUInt8] := by
  simp [toByte, u64_shr_toUInt8, List.range_succ]

/-- `toByte x 1` is the low byte. -/
theorem toByte_one (x : UInt64) : toByte x.toNat 1 = [x.toUInt8] := by
  simp [toByte]

end SlhDsaProof
