import SlhDsaProof.Frame
import SlhDsaProgram

/-!
# Stores as byte writes

Each store the verifier makes is a `writeBytes` of known bytes, which `readBytes` reads back
(`SvmState.readBytes_writeBytes_same`) and which leaves every other byte alone
(`SvmState.writeBytes_mem_outside`). `changes_writeBytes` puts the second fact in `Changes` form,
and `readBytes_splice` reads a field one of whose sub-ranges was rewritten.
-/

open LeanSVM LeanSVM.Verify SlhDsa SlhDsaProgram

namespace SlhDsaProof

theorem writeBytes_append (s : SvmState) (a : UInt64) (xs ys : List UInt8) :
    s.writeBytes a (xs ++ ys) = (s.writeBytes a xs).writeBytes (a + xs.length.toUInt64) ys := by
  induction xs generalizing s a with
  | nil => simp [SvmState.writeBytes]
  | cons x xs ih =>
    simp only [List.cons_append, SvmState.writeBytes, ih, List.length_cons]
    congr 1
    rw [UInt64.add_assoc]; congr 1
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add, Nat.toUInt64]; omega

theorem storeU8_run (s : SvmState) (p off : UInt64) (v : UInt8) :
    storeU8 p off v s = .ok () (s.writeBytes (p + off) [v]) := rfl

theorem storeBe32_run (s : SvmState) (p x : UInt64) :
    storeBe32 p x s = .ok () (s.writeBytes p (toByte x.toNat 4)) := by
  rw [toByte_four]
  simp only [storeBe32, storeU8, rawStoreU8, Bind.bind, SolanaM.bind, SvmState.writeBytes,
    UInt64.add_assoc, UInt64.add_zero]
  rfl

theorem storeBe64_run (s : SvmState) (p x : UInt64) :
    storeBe64 p x s = .ok () (s.writeBytes p (toByte x.toNat 8)) := by
  have hsplit : toByte x.toNat 8 = toByte (x >>> 32).toNat 4 ++ toByte x.toNat 4 := by
    simp [toByte, List.range_succ, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul]
  simp only [storeBe64, Bind.bind, SolanaM.bind, storeBe32_run, hsplit, writeBytes_append,
    toByte_length]
  rfl

theorem writeU32_zero (s : SvmState) (a : UInt64) :
    s.writeU32 a 0 = s.writeBytes a [0, 0, 0, 0] := by
  simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, SvmState.writeBytes,
    UInt64.add_assoc]
  rfl

theorem writeU64_zero (s : SvmState) (a : UInt64) :
    s.writeU64 a 0 = s.writeBytes a [0, 0, 0, 0, 0, 0, 0, 0] := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
    SvmState.writeBytes, UInt64.add_assoc]
  rfl

theorem storeU32_zero_run (s : SvmState) (p off : UInt64) :
    storeU32 p off 0 s = .ok () (s.writeBytes (p + off) [0, 0, 0, 0]) := by
  simp only [storeU32, rawStoreU32, writeU32_zero]

theorem storeU64_zero_run (s : SvmState) (p off : UInt64) :
    storeU64 p off 0 s = .ok () (s.writeBytes (p + off) [0, 0, 0, 0, 0, 0, 0, 0]) := by
  simp only [storeU64, rawStoreU64, writeU64_zero]

/-! ### Writes inside the scratch -/

theorem scratch_toNat {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) {a : Nat} (ha : a ≤ SCRATCH) :
    (S + a.toUInt64).toNat = S.toNat + a := by
  rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega

/-- A byte-string write at scratch offset `a` changes only offsets `a … a + |bs| − 1`. -/
theorem changes_writeBytes {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) (s : SvmState)
    {a : Nat} {bs : List UInt8} (h : a + bs.length ≤ SCRATCH) :
    Changes S (fun k => a ≤ k ∧ k < a + bs.length) s (s.writeBytes (S + a.toUInt64) bs) := by
  intro y hy
  have ha := scratch_toNat hS (a := a) (by omega)
  apply SvmState.writeBytes_mem_outside _ _ _ _ (by omega)
  rw [ha]
  rcases Nat.lt_or_ge y.toNat (S.toNat + a) with h1 | h1
  · exact Or.inl h1
  · rcases Nat.lt_or_ge y.toNat (S.toNat + a + bs.length) with h2 | h2
    · exact absurd ⟨by omega, by omega⟩ (hy (y.toNat - S.toNat) (by omega) (by omega))
    · exact Or.inr h2

/-- The bytes a write at scratch offset `a` leaves behind. -/
theorem readBytes_writeBytes_scratch {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64)
    (s : SvmState) {a : Nat} {bs : List UInt8} (h : a + bs.length ≤ SCRATCH) :
    (s.writeBytes (S + a.toUInt64) bs).readBytes (S + a.toUInt64) bs.length = bs :=
  SvmState.readBytes_writeBytes_same _ _ _ (by rw [scratch_toNat hS (by omega)]; omega)

/-- A field at scratch offset `a` of `n` bytes, after a step that changed at most offsets
`o … o + m − 1` inside it and left `m` bytes `v` there: the old bytes before, `v`, the old bytes
after. -/
theorem readBytes_splice {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) {s s' : SvmState}
    {a n o m : Nat} {v : List UInt8} (hao : a ≤ o) (hon : o + m ≤ a + n) (hn : a + n ≤ SCRATCH)
    (hch : Changes S (fun k => o ≤ k ∧ k < o + m) s s')
    (hv : s'.readBytes (S + o.toUInt64) m = v) :
    s'.readBytes (S + a.toUInt64) n =
      (s.readBytes (S + a.toUInt64) n).take (o - a) ++ v ++
        (s.readBytes (S + a.toUInt64) n).drop (o - a + m) := by
  have split : ∀ t : SvmState, t.readBytes (S + a.toUInt64) n =
      t.readBytes (S + a.toUInt64) (o - a) ++ t.readBytes (S + o.toUInt64) m ++
        t.readBytes (S + (o + m).toUInt64) (a + n - (o + m)) := by
    intro t
    have e1 : n = (o - a) + (m + (a + n - (o + m))) := by omega
    conv => lhs; rw [e1]
    rw [readBytes_add, readBytes_add, List.append_assoc]
    congr 2
    · congr 1; apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, Nat.toUInt64]; omega
    · congr 1; apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, Nat.toUInt64]; omega
  have hlen := readBytes_length s (S + a.toUInt64) (o - a)
  rw [split s', split s, hv]
  rw [hch.readBytes_scratch hS (a := a) (n := o - a) (by omega)
      (fun k h1 h2 hw => by omega),
    hch.readBytes_scratch hS (a := o + m) (n := a + n - (o + m)) (by omega)
      (fun k h1 h2 hw => by omega)]
  have hl2 := readBytes_length s (S + o.toUInt64) m
  generalize s.readBytes (S + a.toUInt64) (o - a) = A at hlen ⊢
  generalize s.readBytes (S + o.toUInt64) m = B at hl2 ⊢
  generalize s.readBytes (S + (o + m).toUInt64) (a + n - (o + m)) = C
  rw [List.append_assoc A B C]
  have ht : (A ++ (B ++ C)).take (o - a) = A := by
    rw [← hlen]; exact List.take_left
  have hd : (A ++ (B ++ C)).drop (o - a + m) = C := by
    rw [← hlen, ← hl2, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show A.length + B.length - A.length = B.length by omega, List.drop_left]
  rw [ht, hd]

end SlhDsaProof
