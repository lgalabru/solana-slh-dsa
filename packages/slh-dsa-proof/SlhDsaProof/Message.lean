import SlhDsaProof.Tree

/-!
# Layer 5: the message digest

`H_msg` (FIPS 205, Section 11.2.1) as the program computes it: one `sol_sha256` over five slices,
then the single MGF1 block over four, each slice pointing where its bytes already are.
-/

open LeanSVM LeanSVM.Verify SlhDsa SlhDsaProgram

namespace SlhDsaProof

/-- Slice descriptors `k, k + 1, …` at scratch offset `264 + 16k` hold these `(ptr, len)`. -/
def SlicesAre (s : SvmState) (S : UInt64) : Nat → List (UInt64 × UInt64) → Prop
  | _, [] => True
  | k, (p, l) :: rest =>
    s.readU64 (S + (264 + 16 * k).toUInt64) = p ∧ s.readU64 (S + (272 + 16 * k).toUInt64) = l ∧
      SlicesAre s S (k + 1) rest

/-- What `sol_sha256` reads: the ranges the descriptors point at, in order. -/
theorem readSliceVec_of {S : UInt64} (s : SvmState) :
    ∀ (L : List (UInt64 × UInt64)) (k : Nat), SlicesAre s S k L →
    s.readSliceVec (S + (264 + 16 * k).toUInt64) L.length =
      (L.map fun pl => s.readBytes pl.1 pl.2.toNat).flatten
  | [], _, _ => by simp [SvmState.readSliceVec]
  | (p, l) :: rest, k, ⟨hp, hl, hrest⟩ => by
    simp only [List.length_cons, SvmState.readSliceVec, List.map_cons, List.flatten_cons]
    have e8 : S + (264 + 16 * k).toUInt64 + 8 = S + (272 + 16 * k).toUInt64 := by
      rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, Nat.toUInt64]; omega
    have e16 : S + (264 + 16 * k).toUInt64 + 16 = S + (264 + 16 * (k + 1)).toUInt64 := by
      rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, Nat.toUInt64]; omega
    rw [e8, hp, hl, e16, readSliceVec_of s rest (k + 1) hrest]

/-- `setSlice k p l` for one of the six descriptors. -/
theorem setSlice_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) (s : SvmState) (k : Nat)
    (hk : k < 6) (p l : UInt64) :
    ∃ s', setSlice S k.toUInt64 p l s = .ok () s' ∧
      s'.readU64 (S + (264 + 16 * k).toUInt64) = p ∧ s'.readU64 (S + (272 + 16 * k).toUInt64) = l ∧
      Changes S (fun x => 264 + 16 * k ≤ x ∧ x < 280 + 16 * k) s s' := by
  have hS' := hS; unfold SCRATCH at hS'
  have e0 : S + Scratch.slices + k.toUInt64 * 16 = S + (264 + 16 * k).toUInt64 := by
    rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
    simp [Scratch.slices, UInt64.toNat_add, UInt64.toNat_mul, Nat.toUInt64]; omega
  have e8 : S + Scratch.slices + (k.toUInt64 * 16 + 8) = S + (272 + 16 * k).toUInt64 := by
    rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
    simp [Scratch.slices, UInt64.toNat_add, UInt64.toNat_mul, Nat.toUInt64]; omega
  have n0 : (S + (264 + 16 * k).toUInt64).toNat = S.toNat + 264 + 16 * k := by
    rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
  have n8 : (S + (272 + 16 * k).toUInt64).toNat = S.toNat + 272 + 16 * k := by
    rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
  refine ⟨_, by rw [setSlice_run, e0, e8], ?_, readU64_writeU64_same' _ _ _, ?_⟩
  · rw [readU64_congr (s2 := s.writeU64 (S + (264 + 16 * k).toUInt64) p) (by omega)
      (fun y h1 h2 => mem_writeU64_outside (by omega) (by omega))]
    exact readU64_writeU64_same' _ _ _
  · intro y hy
    rw [mem_writeU64_outside (by omega) ?_, mem_writeU64_outside (by omega) ?_]
    · rcases Nat.lt_or_ge y.toNat (S.toNat + 264 + 16 * k) with h | h
      · exact Or.inl (by omega)
      · rcases Nat.lt_or_ge y.toNat (S.toNat + 272 + 16 * k) with h' | h'
        · exact absurd ⟨by omega, by omega⟩ (hy (y.toNat - S.toNat) (by unfold SCRATCH; omega) (by omega))
        · exact Or.inr (by omega)
    · rcases Nat.lt_or_ge y.toNat (S.toNat + 272 + 16 * k) with h | h
      · exact Or.inl (by omega)
      · rcases Nat.lt_or_ge y.toNat (S.toNat + 280 + 16 * k) with h' | h'
        · exact absurd ⟨by omega, by omega⟩ (hy (y.toNat - S.toNat) (by unfold SCRATCH; omega) (by omega))
        · exact Or.inr (by omega)

/-- A region outside the scratch that does not wrap. -/
def Outside (S p : UInt64) (n : Nat) : Prop :=
  p.toNat + n ≤ 2 ^ 64 ∧ (p.toNat + n ≤ S.toNat ∨ S.toNat + SCRATCH ≤ p.toNat)

/-- Offsets `hMsg` changes: the hash output, the digest, the inner hash, slice descriptors 0 to 4. -/
def HMsgScratch (k : Nat) : Prop :=
  (88 ≤ k ∧ k < 120) ∨ (152 ≤ k ∧ k < 184) ∨ (224 ≤ k ∧ k < 256) ∨ (264 ≤ k ∧ k < 344)

/-- `H_msg` (Section 11.2.1) as the program computes it: `SHA-256(R ‖ PK.seed ‖ inner ‖ 0⁴)` with
`inner = SHA-256(R ‖ PK ‖ 0 ‖ |ctx| ‖ ctx ‖ M)`, into `digest`. -/
theorem hMsg_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) (hal : S.toNat % 8 = 0)
    (s : SvmState) (R pk ctx msg msgLen : UInt64)
    (hR : Outside S R 16) (hpk : Outside S pk 32)
    (hctx : Outside S ctx (1 + (s.readU8 ctx).toNat)) (hmsg : Outside S msg msgLen.toNat)
    (hzero : s.readBytes (S + 256) 4 = [0, 0, 0, 0]) :
    ∃ s', hMsg S R pk ctx msg msgLen s = .ok () s' ∧
      s'.readBytes (S + 152) 32 =
        Sha256.hash (s.readBytes R 16 ++ (s.readBytes pk 32).take 16 ++
          Sha256.hash (s.readBytes R 16 ++ s.readBytes pk 32 ++ [0] ++
            s.readBytes ctx (1 + (s.readU8 ctx).toNat) ++ s.readBytes msg msgLen.toNat) ++
          [0, 0, 0, 0]) ∧
      Changes S HMsgScratch s s' := by
  have hS' := hS; unfold SCRATCH at hS'
  unfold Outside at hR hpk hctx hmsg; unfold SCRATCH at hR hpk hctx hmsg
  let c := (s.readU8 ctx).toUInt64
  have hc : c.toNat = (s.readU8 ctx).toNat := by simp [c]
  -- the first hash: five slices
  obtain ⟨s1, h1, a1, l1, c1⟩ := setSlice_spec hS s 0 (by decide) R N64
  obtain ⟨s2, h2, a2, l2, c2⟩ := setSlice_spec hS s1 1 (by decide) pk PK64
  obtain ⟨s3, h3, a3, l3, c3⟩ := setSlice_spec hS s2 2 (by decide) (S + Scratch.zeros) 1
  obtain ⟨s4, h4, a4, l4, c4⟩ := setSlice_spec hS s3 3 (by decide) ctx (1 + c)
  obtain ⟨s5, h5, a5, l5, c5⟩ := setSlice_spec hS s4 4 (by decide) msg msgLen
  have c25 := (c2.trans c3).trans (c4.trans c5)
  have c35 := c3.trans (c4.trans c5)
  have c45 := c4.trans c5
  have c15 := c1.trans c25
  have hsl5 : SlicesAre s5 S 0 [(R, N64), (pk, PK64), (S + Scratch.zeros, 1), (ctx, 1 + c), (msg, msgLen)] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · exact (c25.readU64_scratch hS (a := 264) (by decide) (fun k h1 h2 hk => by omega)).trans a1
    · exact (c25.readU64_scratch hS (a := 272) (by decide) (fun k h1 h2 hk => by omega)).trans l1
    · exact (c35.readU64_scratch hS (a := 280) (by decide) (fun k h1 h2 hk => by omega)).trans a2
    · exact (c35.readU64_scratch hS (a := 288) (by decide) (fun k h1 h2 hk => by omega)).trans l2
    · exact (c45.readU64_scratch hS (a := 296) (by decide) (fun k h1 h2 hk => by omega)).trans a3
    · exact (c45.readU64_scratch hS (a := 304) (by decide) (fun k h1 h2 hk => by omega)).trans l3
    · exact (c5.readU64_scratch hS (a := 312) (by decide) (fun k h1 h2 hk => by omega)).trans a4
    · exact (c5.readU64_scratch hS (a := 320) (by decide) (fun k h1 h2 hk => by omega)).trans l4
    · exact a5
    · exact l5
  have hv5 := readSliceVec_of s5 _ 0 hsl5
  have hRead : ∀ p n, p.toNat + n ≤ 2 ^ 64 → (p.toNat + n ≤ S.toNat ∨ S.toNat + 920 ≤ p.toNat) →
      s5.readBytes p n = s.readBytes p n := fun p n h1 h2 =>
    c15.readBytes_outside h1 (by unfold SCRATCH; omega)
  have hz5 : s5.readBytes (S + Scratch.zeros) 1 = [0] := by
    show s5.readBytes (S + (256 : Nat).toUInt64) 1 = _
    rw [c15.readBytes_scratch hS (a := 256) (n := 1) (by decide) (fun k h1 h2 hk => by omega)]
    rw [readBytes_take s _ (show 1 ≤ 4 by decide)]
    show List.take 1 (s.readBytes (S + 256) 4) = _
    rw [hzero]; rfl
  have hmsg1 : s5.readSliceVec (S + Scratch.slices) 5 =
      s.readBytes R 16 ++ s.readBytes pk 32 ++ [0] ++ s.readBytes ctx (1 + (s.readU8 ctx).toNat) ++
        s.readBytes msg msgLen.toNat := by
    have e : S + Scratch.slices = S + (264 + 16 * 0 : Nat).toUInt64 := rfl
    rw [e, show (5 : Nat) = [(R, N64), (pk, PK64), (S + Scratch.zeros, (1 : UInt64)), (ctx, 1 + c),
      (msg, msgLen)].length from rfl, hv5]
    have hc1 : (1 + c).toNat = 1 + (s.readU8 ctx).toNat := by
      rw [UInt64.toNat_add, hc]; simp; have := (s.readU8 ctx).toNat_lt; omega
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      show N64.toNat = 16 from rfl, show PK64.toNat = 32 from rfl, show (1 : UInt64).toNat = 1 from rfl,
      hc1, hz5]
    rw [hRead R 16 (by omega) (by omega), hRead pk 32 (by omega) (by omega),
      hRead ctx _ (by omega) (by omega), hRead msg _ (by omega) (by omega)]
    simp only [List.append_assoc]
  -- the inner hash, then its 32 bytes into `inner`
  have hres : S + Scratch.hash ≠ 0 := by
    intro h; have := congrArg UInt64.toNat h
    rw [scratch_add_toNat hS (o := Scratch.hash) (by decide)] at this; simp [Scratch.hash] at this
  have hvals : S + Scratch.slices ≠ 0 := by
    intro h; have := congrArg UInt64.toNat h
    rw [scratch_add_toNat hS (o := Scratch.slices) (by decide)] at this; simp [Scratch.slices] at this
  let d1 := Sha256.hash (s5.readSliceVec (S + Scratch.slices) 5)
  let s6 := s5.writeBytes (S + Scratch.hash) d1
  have h6 : hashSlices S 5 s5 = .ok () s6 := hashSlices_run s5 S 5 hres hvals hal (by decide)
  have c6 := changes_writeBytes hS s5 (a := 88) (bs := d1) (by simp [d1, Sha256.hash_length]; unfold SCRATCH; omega)
  rw [show (88 : Nat).toUInt64 = Scratch.hash from rfl, show d1.length = 32 from Sha256.hash_length _] at c6
  have hd6 : s6.readBytes (S + Scratch.hash) 32 = d1 := by
    have := readBytes_writeBytes_scratch hS s5 (a := 88) (bs := d1) (by simp [d1, Sha256.hash_length]; unfold SCRATCH; omega)
    rwa [show d1.length = 32 from Sha256.hash_length _] at this
  obtain ⟨s7, h7, v7, c7⟩ := copy16_at hS (s := s6) (o := Scratch.inner) (by decide) (S + Scratch.hash)
    (by rw [scratch_add_toNat hS (o := Scratch.hash) (by decide)]; simp [Scratch.hash]; omega)
    (by rw [scratch_add_toNat hS (o := Scratch.hash) (by decide)]; simp [Scratch.hash, Scratch.inner])
  obtain ⟨s8, h8, v8, c8⟩ := copy16_at hS (s := s7) (o := Scratch.inner + 16) (by decide)
    (S + Scratch.hash + 16)
    (by rw [UInt64.add_assoc, scratch_add_toNat hS (o := Scratch.hash + 16) (by decide)]; simp [Scratch.hash]; omega)
    (by rw [UInt64.add_assoc, scratch_add_toNat hS (o := Scratch.hash + 16) (by decide)]
        simp [Scratch.hash, Scratch.inner])
  have hinner : s8.readBytes (S + Scratch.inner) 32 = d1 := by
    have e1 : s8.readBytes (S + Scratch.inner) 16 = d1.take 16 := by
      rw [c8.readBytes_off hS (o := Scratch.inner) (by decide) (fun k h1 h2 hk => by
        simp [Scratch.inner] at hk h1 h2; omega), v7, readBytes_take s6 _ (show 16 ≤ 32 by decide), hd6]
    have e2 : s8.readBytes (S + (Scratch.inner + 16)) 16 = (d1.drop 16).take 16 := by
      rw [v8, UInt64.add_assoc,
        c7.readBytes_off hS (o := Scratch.hash + 16) (by decide) (fun k h1 h2 hk => by
          simp [Scratch.inner, Scratch.hash] at hk h1 h2; omega),
        ← UInt64.add_assoc, show (16 : UInt64) = (16 : Nat).toUInt64 from rfl,
        ← readBytes_drop s6 _ (show 16 ≤ 32 by decide), hd6]
      rw [List.take_of_length_le (by simp [d1, Sha256.hash_length])]
    rw [show (32 : Nat) = 16 + 16 from rfl, readBytes_add, e1,
      show S + Scratch.inner + (16 : Nat).toUInt64 = S + (Scratch.inner + 16) from UInt64.add_assoc _ _ _,
      e2, List.take_of_length_le (show (d1.drop 16).length ≤ 16 by simp [d1, Sha256.hash_length]),
      List.take_append_drop]
  -- the MGF1 block: four slices
  obtain ⟨s9, h9, a9, l9, c9⟩ := setSlice_spec hS s8 1 (by decide) pk N64
  obtain ⟨s10, h10, a10, l10, c10⟩ := setSlice_spec hS s9 2 (by decide) (S + Scratch.inner) 32
  obtain ⟨s11, h11, a11, l11, c11⟩ := setSlice_spec hS s10 3 (by decide) (S + Scratch.zeros) 4
  have c611 := (c6.trans (c7.trans c8)).trans (c9.trans (c10.trans c11))
  have c911 := c9.trans (c10.trans c11)
  have hsl11 : SlicesAre s11 S 0 [(R, N64), (pk, N64), (S + Scratch.inner, 32), (S + Scratch.zeros, 4)] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · exact (c611.readU64_scratch hS (a := 264) (by decide) (fun k h1 h2 hk => by
        simp [Scratch.inner] at hk; omega)).trans
        ((c25.readU64_scratch hS (a := 264) (by decide) (fun k h1 h2 hk => by omega)).trans a1)
    · exact (c611.readU64_scratch hS (a := 272) (by decide) (fun k h1 h2 hk => by
        simp [Scratch.inner] at hk; omega)).trans
        ((c25.readU64_scratch hS (a := 272) (by decide) (fun k h1 h2 hk => by omega)).trans l1)
    · exact ((c10.trans c11).readU64_scratch hS (a := 280) (by decide) (fun k h1 h2 hk => by omega)).trans a9
    · exact ((c10.trans c11).readU64_scratch hS (a := 288) (by decide) (fun k h1 h2 hk => by omega)).trans l9
    · exact (c11.readU64_scratch hS (a := 296) (by decide) (fun k h1 h2 hk => by omega)).trans a10
    · exact (c11.readU64_scratch hS (a := 304) (by decide) (fun k h1 h2 hk => by omega)).trans l10
    · exact a11
    · exact l11
  have hv11 := readSliceVec_of s11 _ 0 hsl11
  have c111 := c15.trans c611
  have hmsg2 : s11.readSliceVec (S + Scratch.slices) 4 =
      s.readBytes R 16 ++ (s.readBytes pk 32).take 16 ++ d1 ++ [0, 0, 0, 0] := by
    have e : S + Scratch.slices = S + (264 + 16 * 0 : Nat).toUInt64 := rfl
    rw [e, show (4 : Nat) = [(R, N64), (pk, N64), (S + Scratch.inner, (32 : UInt64)),
      (S + Scratch.zeros, (4 : UInt64))].length from rfl, hv11]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      show N64.toNat = 16 from rfl, show (32 : UInt64).toNat = 32 from rfl,
      show (4 : UInt64).toNat = 4 from rfl]
    rw [c111.readBytes_outside (by omega) (by unfold SCRATCH; omega),
      c111.readBytes_outside (by omega) (by unfold SCRATCH; omega),
      c911.readBytes_off hS (o := Scratch.inner) (by decide) (fun k h1 h2 hk => by
        simp [Scratch.inner] at h1 h2; omega), hinner,
      c111.readBytes_off hS (o := Scratch.zeros) (by decide) (fun k h1 h2 hk => by
        simp [Scratch.zeros, Scratch.inner] at hk h1 h2; omega),
      show S + Scratch.zeros = S + 256 from rfl, hzero, readBytes_take s pk (show 16 ≤ 32 by decide)]
    simp only [List.append_assoc]
  -- the MGF1 block's hash, into `digest`
  let d2 := Sha256.hash (s11.readSliceVec (S + Scratch.slices) 4)
  let s12 := s11.writeBytes (S + Scratch.hash) d2
  have h12 : hashSlices S 4 s11 = .ok () s12 := hashSlices_run s11 S 4 hres hvals hal (by decide)
  have c12 := changes_writeBytes hS s11 (a := 88) (bs := d2) (by simp [d2, Sha256.hash_length]; unfold SCRATCH; omega)
  rw [show (88 : Nat).toUInt64 = Scratch.hash from rfl, show d2.length = 32 from Sha256.hash_length _] at c12
  have hd12 : s12.readBytes (S + Scratch.hash) 32 = d2 := by
    have := readBytes_writeBytes_scratch hS s11 (a := 88) (bs := d2) (by simp [d2, Sha256.hash_length]; unfold SCRATCH; omega)
    rwa [show d2.length = 32 from Sha256.hash_length _] at this
  obtain ⟨s13, h13, v13, c13⟩ := copy16_at hS (s := s12) (o := Scratch.digest) (by decide) (S + Scratch.hash)
    (by rw [scratch_add_toNat hS (o := Scratch.hash) (by decide)]; simp [Scratch.hash]; omega)
    (by rw [scratch_add_toNat hS (o := Scratch.hash) (by decide)]; simp [Scratch.hash, Scratch.digest])
  obtain ⟨s14, h14, v14, c14⟩ := copy16_at hS (s := s13) (o := Scratch.digest + 16) (by decide)
    (S + Scratch.hash + 16)
    (by rw [UInt64.add_assoc, scratch_add_toNat hS (o := Scratch.hash + 16) (by decide)]; simp [Scratch.hash]; omega)
    (by rw [UInt64.add_assoc, scratch_add_toNat hS (o := Scratch.hash + 16) (by decide)]
        simp [Scratch.hash, Scratch.digest])
  have hdig : s14.readBytes (S + Scratch.digest) 32 = d2 := by
    have e1 : s14.readBytes (S + Scratch.digest) 16 = d2.take 16 := by
      rw [c14.readBytes_off hS (o := Scratch.digest) (by decide) (fun k h1 h2 hk => by
        simp [Scratch.digest] at hk h1 h2; omega), v13, readBytes_take s12 _ (show 16 ≤ 32 by decide), hd12]
    have e2 : s14.readBytes (S + (Scratch.digest + 16)) 16 = (d2.drop 16).take 16 := by
      rw [v14, UInt64.add_assoc,
        c13.readBytes_off hS (o := Scratch.hash + 16) (by decide) (fun k h1 h2 hk => by
          simp [Scratch.digest, Scratch.hash] at hk h1 h2; omega),
        ← UInt64.add_assoc, show (16 : UInt64) = (16 : Nat).toUInt64 from rfl,
        ← readBytes_drop s12 _ (show 16 ≤ 32 by decide), hd12]
      rw [List.take_of_length_le (by simp [d2, Sha256.hash_length])]
    rw [show (32 : Nat) = 16 + 16 from rfl, readBytes_add, e1,
      show S + Scratch.digest + (16 : Nat).toUInt64 = S + (Scratch.digest + 16) from UInt64.add_assoc _ _ _,
      e2, List.take_of_length_le (show (d2.drop 16).length ≤ 16 by simp [d2, Sha256.hash_length]),
      List.take_append_drop]
  refine ⟨s14, ?_, ?_, ?_⟩
  · simp only [SlhDsaProgram.hMsg, Bind.bind, SolanaM.bind, loadU8, rawLoadU8, UInt64.add_zero]
    have h8' : copy16 (S + Scratch.inner + 16) (S + Scratch.hash + 16) s7 = .ok () s8 := by
      rw [UInt64.add_assoc S Scratch.inner]; exact h8
    have h14' : copy16 (S + Scratch.digest + 16) (S + Scratch.hash + 16) s13 = .ok () s14 := by
      rw [UInt64.add_assoc S Scratch.digest]; exact h14
    simp only [show setSlice S 0 R N64 s = .ok () s1 from h1, show setSlice S 1 pk PK64 s1 = .ok () s2 from h2,
      show setSlice S 2 (S + Scratch.zeros) 1 s2 = .ok () s3 from h3,
      show setSlice S 3 ctx (1 + (s.readU8 ctx).toUInt64) s3 = .ok () s4 from h4,
      show setSlice S 4 msg msgLen s4 = .ok () s5 from h5, h6, h7, h8',
      show setSlice S 1 pk N64 s8 = .ok () s9 from h9,
      show setSlice S 2 (S + Scratch.inner) 32 s9 = .ok () s10 from h10,
      show setSlice S 3 (S + Scratch.zeros) 4 s10 = .ok () s11 from h11, h12, h13, h14']
  · rw [show S + 152 = S + Scratch.digest from rfl, hdig]
    show Sha256.hash (s11.readSliceVec (S + Scratch.slices) 4) = _
    rw [hmsg2]
    show Sha256.hash (_ ++ _ ++ Sha256.hash (s5.readSliceVec (S + Scratch.slices) 5) ++ _) = _
    rw [hmsg1]
  · exact ((c15.trans c611).trans (c12.trans (c13.trans c14))).mono fun k hk => by
      unfold HMsgScratch; simp [Scratch.inner, Scratch.digest] at hk; omega

/-! ### Helpers for `verify` -/

theorem toByte_getElem (x n i : Nat) (h : i < (toByte x n).length) :
    (toByte x n)[i] = (x / 256 ^ (n - 1 - i)).toUInt8 := by
  simp [toByte] at h ⊢

/-- Big-endian bytes and their integer are inverse. -/
theorem toByte_toInt (X : Bytes) : toByte (toInt X) X.length = X := by
  apply List.ext_getElem (by simp [toByte_length])
  intro i h1 h2
  rw [toByte_getElem]
  apply UInt8.toNat_inj.mp
  rw [show X.length - 1 - i = X.length - (i + 1) by omega, ← toInt_byte X i h2]
  simp [Nat.toUInt8]

/-- The address whose compressed form is `G` (22 bytes). -/
def adrsOf (G : Bytes) : Adrs :=
  { layer := toInt (G.take 1), tree := toInt ((G.drop 1).take 8), type := toInt ((G.drop 9).take 1),
    keypair := toInt ((G.drop 10).take 4), word2 := toInt ((G.drop 14).take 4),
    word3 := toInt ((G.drop 18).take 4) }

theorem compress_adrsOf (G : Bytes) (hG : G.length = 22) : (adrsOf G).compress = G := by
  have t : ∀ k n, k + n ≤ 22 → toByte (toInt ((G.drop k).take n)) n = (G.drop k).take n := by
    intro k n h
    have := toByte_toInt ((G.drop k).take n)
    rwa [show ((G.drop k).take n).length = n by simp; omega] at this
  simp only [adrsOf, Adrs.compress]
  rw [show G.take 1 = (G.drop 0).take 1 by simp, t 0 1 (by decide), t 1 8 (by decide), t 9 1 (by decide),
    t 10 4 (by decide), t 14 4 (by decide), t 18 4 (by decide)]
  have step : ∀ k n, (G.drop k).take n ++ G.drop (k + n) = G.drop k := by
    intro k n; rw [← List.drop_drop, List.take_append_drop]
  have h18 : (G.drop 18).take 4 = G.drop 18 := List.take_of_length_le (by simp; omega)
  rw [h18, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
    step 14 4, step 10 4, step 9 1, step 1 8, step 0 1, List.drop_zero]

/-- Two words are equal exactly when their eight bytes are. -/
theorem readU64_eq_iff (s : SvmState) (a b : UInt64) :
    s.readU64 a = s.readU64 b ↔ s.readBytes a 8 = s.readBytes b 8 := by
  constructor
  · intro h
    rw [← readBytes_writeU64_readU64 s a a, h, readBytes_writeU64_readU64 s a b]
  · intro h
    have hk : ∀ k : Nat, k < 8 → s.mem (a + k.toUInt64) = s.mem (b + k.toUInt64) := by
      intro k hk
      have := congrArg (fun l => l[k]?) h
      rw [List.getElem?_eq_getElem (by simp [readBytes_length]; omega),
        List.getElem?_eq_getElem (by simp [readBytes_length]; omega)] at this
      have := Option.some.inj this
      rwa [readBytes_getElem, readBytes_getElem] at this
    simp only [SvmState.readU64, SvmState.readU32]
    have e : ∀ c : UInt64, ∀ k : Nat, c = k.toUInt64 → k < 8 → s.mem (a + c) = s.mem (b + c) := by
      intro c k hc hk8; rw [hc]; exact hk k hk8
    rw [show s.mem a = s.mem b by simpa using hk 0 (by decide)]
    simp only [UInt64.add_assoc]
    rw [e 1 1 rfl (by decide), e 2 2 rfl (by decide), e 3 3 rfl (by decide), e (4 + 1) 5 rfl (by decide),
      e (4 + 2) 6 rfl (by decide), e (4 + 3) 7 rfl (by decide), e 4 4 rfl (by decide)]

/-- `eq16`: whether the 16 bytes at `a` and `b` are equal; it only reads. -/
theorem eq16_run (s : SvmState) (a b : UInt64) :
    eq16 a b s = .ok (decide (s.readBytes a 16 = s.readBytes b 16)) s := by
  have split : ∀ p, s.readBytes p 16 = s.readBytes p 8 ++ s.readBytes (p + 8) 8 := fun p => by
    rw [show (16 : Nat) = 8 + 8 from rfl, readBytes_add]; rfl
  simp only [eq16, loadU64, rawLoadU64, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
    UInt64.add_zero]
  congr 1
  rw [split a, split b]
  have hl : ∀ p, (s.readBytes p 8).length = 8 := fun p => readBytes_length s p 8
  rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, readU64_eq_iff, readU64_eq_iff,
    decide_eq_true_iff]
  exact ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun h => List.append_inj h (by rw [hl, hl])⟩

/-- `H_msg` for SHA2-128s: one MGF1 block, truncated to `m = 30` bytes. -/
theorem hMsg_eq (R seed root M : Bytes) :
    SlhDsa.hMsg SHA2_128s R seed root M =
      (Sha256.hash (R ++ seed ++ Sha256.hash (R ++ seed ++ root ++ M) ++ [0, 0, 0, 0])).take 30 := by
  simp [SlhDsa.hMsg, mgf1, SlhDsa.sha256, show SHA2_128s.m = 30 from rfl, toByte, List.range_succ]

theorem zeros8 : ([0, 0, 0, 0, 0, 0, 0, 0] : List UInt8) = List.replicate 8 0 := rfl

/-- The prologue of `verify`: zero the 48 bytes after `PK.seed` in the prefix, and the 8 zero
bytes. -/
theorem forU8Zero_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) (s : SvmState) :
    ∃ s', verify.forU8Zero S s = .ok () s' ∧
      s'.readBytes (S + 16) 48 = List.replicate 48 0 ∧ s'.readBytes (S + 256) 8 = List.replicate 8 0 ∧
      Changes S (fun k => (16 ≤ k ∧ k < 64) ∨ (256 ≤ k ∧ k < 264)) s s' := by
  let z := List.replicate 8 (0 : UInt8)
  let s1 := s.writeBytes (S + (16 : Nat).toUInt64) (List.replicate 48 0)
  let s2 := s1.writeBytes (S + (256 : Nat).toUInt64) z
  have hrun : verify.forU8Zero S s = .ok () s2 := by
    simp only [verify.forU8Zero, Bind.bind, SolanaM.bind, storeU64_zero_run, zeros8]
    have e : List.replicate 48 (0 : UInt8) = z ++ (z ++ (z ++ (z ++ (z ++ z)))) := rfl
    show _ = SvmStep.ok () ((s.writeBytes (S + (16 : Nat).toUInt64) (z ++ (z ++ (z ++ (z ++ (z ++ z)))))).writeBytes _ z)
    simp only [writeBytes_append, z, List.length_replicate, UInt64.add_assoc]
    rfl
  have c1 := changes_writeBytes hS s (a := 16) (bs := List.replicate 48 0) (by simp; unfold SCRATCH; omega)
  have c2 := changes_writeBytes hS s1 (a := 256) (bs := z) (by simp [z]; unfold SCRATCH; omega)
  refine ⟨s2, hrun, ?_, ?_, (c1.trans c2).mono fun k hk => by simp [z] at hk; omega⟩
  · rw [show S + 16 = S + (16 : Nat).toUInt64 from rfl,
      c2.readBytes_scratch hS (a := 16) (n := 48) (by decide) (fun k h1 h2 hk => by simp [z] at hk; omega)]
    have := readBytes_writeBytes_scratch hS s (a := 16) (bs := List.replicate 48 0) (by simp; unfold SCRATCH; omega)
    rw [List.length_replicate] at this; exact this
  · have := readBytes_writeBytes_scratch hS s1 (a := 256) (bs := z) (by simp [z]; unfold SCRATCH; omega)
    rw [show z.length = 8 from rfl] at this; exact this

end SlhDsaProof
