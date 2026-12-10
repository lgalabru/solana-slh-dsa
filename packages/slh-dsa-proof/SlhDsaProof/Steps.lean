import SlhDsaProof.Address

/-!
# The primitives in frame form

`tweak1`, `tweak2` and `copy16`, restated for outputs inside the scratch (`S + o`) with their
effect as a `Changes` frame, the form the loops compose. Inputs are anywhere that does not
overlap the slice descriptors the step writes.
-/

open LeanSVM LeanSVM.Verify SlhDsa SlhDsaProgram

namespace SlhDsaProof

/-- Offsets the hash steps always change: the hash output and slice descriptors 1 and 2. -/
def HashScratch (k : Nat) : Prop := (88 ≤ k ∧ k < 120) ∨ (280 ≤ k ∧ k < 312)

theorem scratch_add_toNat {S o : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) (ho : o.toNat ≤ SCRATCH) :
    (S + o).toNat = S.toNat + o.toNat :=
  toNat_add_of_lt (by unfold SCRATCH at *; omega)

/-- Turn a "three ranges kept" frame into `Changes`. -/
theorem changes_of_frame {S o : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64)
    (ho : o.toNat + 16 ≤ SCRATCH)
    {s s' : SvmState} (hi : Nat)
    (hf : ∀ y : UInt64, (y.toNat < S.toNat + 88 ∨ S.toNat + 120 ≤ y.toNat) →
      (y.toNat < S.toNat + 280 ∨ S.toNat + hi ≤ y.toNat) →
      (y.toNat < (S + o).toNat ∨ (S + o).toNat + 16 ≤ y.toNat) → s'.mem y = s.mem y)
    (hhi : hi ≤ 312) :
    Changes S (fun k => HashScratch k ∨ (o.toNat ≤ k ∧ k < o.toNat + 16)) s s' := by
  intro y hy
  have hso := scratch_add_toNat hS (o := o) (by omega)
  apply hf y
  · rcases Nat.lt_or_ge y.toNat (S.toNat + 88) with h | h
    · exact Or.inl h
    · rcases Nat.lt_or_ge y.toNat (S.toNat + 120) with h' | h'
      · exact absurd (Or.inl (Or.inl ⟨by omega, by omega⟩))
          (hy (y.toNat - S.toNat) (by unfold SCRATCH; omega) (by omega))
      · exact Or.inr h'
  · rcases Nat.lt_or_ge y.toNat (S.toNat + 280) with h | h
    · exact Or.inl h
    · rcases Nat.lt_or_ge y.toNat (S.toNat + hi) with h' | h'
      · exact absurd (Or.inl (Or.inr ⟨by omega, by omega⟩))
          (hy (y.toNat - S.toNat) (by unfold SCRATCH; omega) (by omega))
      · exact Or.inr h'
  · rw [hso]
    rcases Nat.lt_or_ge y.toNat (S.toNat + o.toNat) with h | h
    · exact Or.inl h
    · rcases Nat.lt_or_ge y.toNat (S.toNat + o.toNat + 16) with h' | h'
      · exact absurd (Or.inr ⟨by omega, by omega⟩)
          (hy (y.toNat - S.toNat) (by unfold SCRATCH at *; omega) (by omega))
      · exact Or.inr h'

/-- Where a step's output may go: inside the scratch, past the hash output, clear of the slice
descriptors. -/
structure OutOk (o : UInt64) : Prop where
  lo : 120 ≤ o.toNat
  hi : o.toNat + 16 ≤ SCRATCH
  slices : o.toNat + 16 ≤ 264 ∨ 312 ≤ o.toNat

/-- `F`/`T_ℓ` into scratch offset `o`. -/
theorem tweak1_at {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) (hal : S.toNat % 8 = 0)
    {s : SvmState} {seed : Bytes} {a : Adrs} (hP : PrefixHolds s S seed a) {o : UInt64}
    (ho : OutOk o) (x xLen : UInt64) (hx : x.toNat + xLen.toNat ≤ 2 ^ 64)
    (hxD : x.toNat + xLen.toNat ≤ S.toNat + 280 ∨ S.toNat + 296 ≤ x.toNat) :
    ∃ s', tweak1 S (S + o) x xLen s = .ok () s' ∧
      s'.readBytes (S + o) 16 = thash SHA2_128s seed a (s.readBytes x xLen.toNat) ∧
      PrefixHolds s' S seed a ∧
      Changes S (fun k => HashScratch k ∨ (o.toNat ≤ k ∧ k < o.toNat + 16)) s s' := by
  have hso := scratch_add_toNat hS (o := o) (by have := ho.hi; omega)
  have := ho.lo; have := ho.hi; have := ho.slices
  obtain ⟨s', hrun, hout, hP', hf⟩ := tweak1_spec s S (S + o) x xLen seed a hP (by unfold SCRATCH at hS; exact hS)
    hal hx hxD (by unfold SCRATCH at *; omega) (by omega) (by omega)
  exact ⟨s', hrun, hout, hP', changes_of_frame hS (by omega) 296 hf (by decide)⟩

/-- `H` into scratch offset `o`. -/
theorem tweak2_at {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) (hal : S.toNat % 8 = 0)
    {s : SvmState} {seed : Bytes} {a : Adrs} (hP : PrefixHolds s S seed a) {o : UInt64}
    (ho : OutOk o) (left right : UInt64) (hl : left.toNat + 16 ≤ 2 ^ 64)
    (hlD : left.toNat + 16 ≤ S.toNat + 280 ∨ S.toNat + 312 ≤ left.toNat)
    (hr : right.toNat + 16 ≤ 2 ^ 64)
    (hrD : right.toNat + 16 ≤ S.toNat + 280 ∨ S.toNat + 312 ≤ right.toNat) :
    ∃ s', tweak2 S (S + o) left right s = .ok () s' ∧
      s'.readBytes (S + o) 16 =
        thash SHA2_128s seed a (s.readBytes left 16 ++ s.readBytes right 16) ∧
      PrefixHolds s' S seed a ∧
      Changes S (fun k => HashScratch k ∨ (o.toNat ≤ k ∧ k < o.toNat + 16)) s s' := by
  have hso := scratch_add_toNat hS (o := o) (by have := ho.hi; omega)
  have := ho.lo; have := ho.hi; have := ho.slices
  obtain ⟨s', hrun, hout, hP', hf⟩ := tweak2_spec s S (S + o) left right seed a hP
    (by unfold SCRATCH at hS; exact hS) hal hl hlD hr hrD (by unfold SCRATCH at *; omega)
    (by omega) (by omega)
  exact ⟨s', hrun, hout, hP', changes_of_frame hS (by omega) 312 hf (by decide)⟩

/-- `copy16` into scratch offset `o` from anywhere disjoint. -/
theorem copy16_at {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) {s : SvmState} {o : UInt64}
    (ho : o.toNat + 16 ≤ SCRATCH) (src : UInt64) (hs : src.toNat + 16 ≤ 2 ^ 64)
    (hdisj : S.toNat + o.toNat + 16 ≤ src.toNat ∨ src.toNat + 16 ≤ S.toNat + o.toNat) :
    ∃ s', copy16 (S + o) src s = .ok () s' ∧ s'.readBytes (S + o) 16 = s.readBytes src 16 ∧
      Changes S (fun k => o.toNat ≤ k ∧ k < o.toNat + 16) s s' := by
  have hso := scratch_add_toNat hS (o := o) (by omega)
  obtain ⟨s', hrun, hout, hf⟩ := copy16_spec s (S + o) src (by unfold SCRATCH at *; omega) hs
    (by omega)
  refine ⟨s', hrun, hout, fun y hy => hf y ?_⟩
  rw [hso]
  rcases Nat.lt_or_ge y.toNat (S.toNat + o.toNat) with h | h
  · exact Or.inl h
  · rcases Nat.lt_or_ge y.toNat (S.toNat + o.toNat + 16) with h' | h'
    · exact absurd ⟨by omega, by omega⟩ (hy (y.toNat - S.toNat) (by omega) (by omega))
    · exact Or.inr h'

end SlhDsaProof
