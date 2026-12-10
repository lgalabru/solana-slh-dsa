import SlhDsaProof.Steps
import SlhDsaProof.Loads
import SlhDsaProof.Lists

/-!
# Layer 3: WOTS+ chains

`SlhDsaProgram.chain` applies `F` in place to a 16-byte value in the scratch, from position `j`
up to `w − 1`, setting the hash address before each step: FIPS 205's Algorithm 5,
`SlhDsa.chain`, with `s = w − 1 − j` steps.
-/

open LeanSVM LeanSVM.Verify SlhDsa SlhDsaProgram

namespace SlhDsaProof

/-- `chain` sets the hash address on every step, so the address it starts from does not matter. -/
theorem chain_word3 (p : Params) (X : Bytes) (i n : Nat) (seed : Bytes) (a : Adrs) (w : Nat) :
    SlhDsa.chain p X i n seed { a with word3 := w } = SlhDsa.chain p X i n seed a := rfl

theorem chain_zero (p : Params) (X : Bytes) (i : Nat) (seed : Bytes) (a : Adrs) :
    SlhDsa.chain p X i 0 seed a = X := rfl

theorem chain_succ (p : Params) (X : Bytes) (i n : Nat) (seed : Bytes) (a : Adrs) :
    SlhDsa.chain p X i (n + 1) seed a =
      SlhDsa.chain p (thash p seed { a with word3 := i } X) (i + 1) n seed a := by
  simp [SlhDsa.chain, List.range'_succ]

theorem chainEnd_toNat : CHAIN_END.toNat = 15 := rfl

/-- The address fields `chain` may change: the hash address. -/
def ChainScratch (o : UInt64) (k : Nat) : Prop :=
  (82 ≤ k ∧ k < 86) ∨ HashScratch k ∨ (o.toNat ≤ k ∧ k < o.toNat + 16)

/-- Algorithm 5 on the 16 bytes at scratch offset `o`, from position `j`: the value becomes
`chain(X, j, w − 1 − j, PK.seed, ADRS)`. -/
theorem chain_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) (hal : S.toNat % 8 = 0)
    {seed : Bytes} {o : UInt64} (ho : OutOk o) (ho2 : 296 ≤ o.toNat) :
    ∀ (n : Nat) (j : UInt64) (s : SvmState) (a : Adrs), CHAIN_END.toNat - j.toNat = n →
    PrefixHolds s S seed a →
    ∃ s', SlhDsaProgram.chain S (S + o) j s = .ok () s' ∧
      s'.readBytes (S + o) 16 =
        SlhDsa.chain SHA2_128s (s.readBytes (S + o) 16) j.toNat (15 - j.toNat) seed a ∧
      (∃ w, PrefixHolds s' S seed { a with word3 := w }) ∧
      Changes S (ChainScratch o) s s'
  | 0, j, s, a, hn, hP => by
    rw [chainEnd_toNat] at hn
    have hj : ¬ j < CHAIN_END := by
      intro h; have := UInt64.lt_iff_toNat_lt.mp h; rw [chainEnd_toNat] at this; omega
    rw [SlhDsaProgram.chain, dite_neg' hj]
    exact ⟨s, rfl, by rw [show 15 - j.toNat = 0 by omega, chain_zero], ⟨a.word3, hP⟩,
      Changes.refl _ _ _⟩
  | n + 1, j, s, a, hn, hP => by
    rw [chainEnd_toNat] at hn
    have hj : j < CHAIN_END := by
      apply UInt64.lt_iff_toNat_lt.mpr; rw [chainEnd_toNat]; omega
    have hj1 : (j + 1).toNat = j.toNat + 1 := LeanSVM.Loop.toNat_succ_of_lt hj
    have hso := scratch_add_toNat hS (o := o) (by have := ho.hi; omega)
    have := ho.hi
    obtain ⟨s1, h1, hP1, hc1⟩ := setWord3_spec hS hP j
    obtain ⟨s2, h2, hout2, hP2, hc2⟩ := tweak1_at hS hal hP1 ho (S + o) N64
      (by rw [show N64.toNat = 16 from rfl]; unfold SCRATCH at *; omega)
      (by rw [show N64.toNat = 16 from rfl]; omega)
    obtain ⟨s3, h3, hout3, ⟨w, hP3⟩, hc3⟩ :=
      chain_spec hS hal ho ho2 n (j + 1) s2 { a with word3 := j.toNat }
        (by rw [chainEnd_toNat, hj1]; omega) hP2
    refine ⟨s3, ?_, ?_, ⟨w, hP3⟩, ?_⟩
    · rw [SlhDsaProgram.chain, dite_pos' hj]
      simp only [Bind.bind, SolanaM.bind, h1, h2, h3]
    · rw [hout3, hout2, show N64.toNat = 16 from rfl, chain_word3, hj1,
        show 15 - j.toNat = (15 - (j.toNat + 1)) + 1 by omega, chain_succ]
      congr 2
      exact hc1.readBytes_scratch hS (a := o.toNat) (n := 16) (by omega)
        (fun k h1 h2 hw => by omega) |> fun h => by
          rwa [show S + o.toNat.toUInt64 = S + o by simp [Nat.toUInt64]] at h
    · exact (hc1.trans (hc2.trans hc3)).mono fun k hk => by
        unfold ChainScratch HashScratch at *; omega

/-! ### WOTS+ digits -/

/-- A scratch address the program computes as `S + c + i`, as an offset. -/
theorem addr_norm (S c i : UInt64) :
    S + c + i = S + (c.toNat + i.toNat).toUInt64 := by
  rw [UInt64.add_assoc]; congr 1

theorem n64_toNat : N64.toNat = 16 := rfl

theorem messageDigits_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) :
    ∀ (n : Nat) (b : UInt64) (s : SvmState), N64.toNat - b.toNat = n →
    ∃ s', messageDigits S b s = .ok () s' ∧
      s'.readBytes (S + (184 + 2 * b.toNat).toUInt64) (2 * n) =
        nib (s.readBytes (S + (136 + b.toNat).toUInt64) n) ∧
      Changes S (fun k => 184 + 2 * b.toNat ≤ k ∧ k < 216) s s'
  | 0, b, s, hn => by
    rw [n64_toNat] at hn
    have hb : ¬ b < N64 := by
      intro h; have := UInt64.lt_iff_toNat_lt.mp h; rw [n64_toNat] at this; omega
    rw [messageDigits, dite_neg' hb]
    exact ⟨s, rfl, by simp [SvmState.readBytes, nib], Changes.refl _ _ _⟩
  | n + 1, b, s, hn => by
    rw [n64_toNat] at hn
    have hb : b < N64 := by
      apply UInt64.lt_iff_toNat_lt.mpr; rw [n64_toNat]; omega
    have hb1 : (b + 1).toNat = b.toNat + 1 := LeanSVM.Loop.toNat_succ_of_lt hb
    -- the byte, and the two nibbles written for it
    let x := s.readU8 (S + (136 + b.toNat).toUInt64)
    have eload : S + Scratch.node + b = S + (136 + b.toNat).toUInt64 :=
      addr_norm S 136 b
    have e0 : S + Scratch.digits + 2 * b = S + (184 + 2 * b.toNat).toUInt64 := by
      rw [UInt64.add_assoc]; congr 1
      apply UInt64.toNat_inj.mp; simp [Scratch.digits, UInt64.toNat_add, UInt64.toNat_mul, Nat.toUInt64]
    have e1 : S + Scratch.digits + (2 * b + 1) = S + (184 + 2 * b.toNat).toUInt64 + (1 : Nat).toUInt64 := by
      rw [UInt64.add_assoc, UInt64.add_assoc]; congr 1
      apply UInt64.toNat_inj.mp; simp [Scratch.digits, UInt64.toNat_add, UInt64.toNat_mul, Nat.toUInt64]; omega
    let A := S + (184 + 2 * b.toNat).toUInt64
    let s2 := (s.writeBytes A [x >>> 4]).writeBytes (A + (1 : Nat).toUInt64) [x &&& 15]
    have hs2 : s2 = s.writeBytes A [x >>> 4, x &&& 15] := by
      rw [show [x >>> 4, x &&& 15] = [x >>> 4] ++ [x &&& 15] from rfl, writeBytes_append]; rfl
    have hc2 := changes_writeBytes hS s (a := 184 + 2 * b.toNat) (bs := [x >>> 4, x &&& 15])
      (by unfold SCRATCH; simp; omega)
    rw [← hs2] at hc2
    obtain ⟨s3, h3, hd3, hc3⟩ := messageDigits_spec hS n (b + 1) s2 (by rw [n64_toNat, hb1]; omega)
    refine ⟨s3, ?_, ?_, ?_⟩
    · rw [messageDigits, dite_pos' hb]
      simp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8, storeU8_run, eload, e0, e1]
      exact h3
    · -- the two nibbles of byte `b`, then the rest
      have hA2 : s3.readBytes A 2 = [x >>> 4, x &&& 15] := by
        rw [hc3.readBytes_scratch hS (a := 184 + 2 * b.toNat) (n := 2) (by unfold SCRATCH; omega)
          (fun k h1 h2 hw => by rw [hb1] at hw; omega), hs2]
        exact readBytes_writeBytes_scratch hS s (bs := [x >>> 4, x &&& 15]) (by unfold SCRATCH; simp; omega)
      have hnext : S + (184 + 2 * b.toNat).toUInt64 + (2 : Nat).toUInt64 =
          S + (184 + 2 * (b + 1).toNat).toUInt64 := by
        rw [UInt64.add_assoc, hb1]; congr 1
        apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, Nat.toUInt64]; omega
      have hnode : S + (136 + b.toNat).toUInt64 + 1 = S + (136 + (b + 1).toNat).toUInt64 := by
        rw [UInt64.add_assoc, hb1]; congr 1
        apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, Nat.toUInt64]; omega
      have hrest : s2.readBytes (S + (136 + (b + 1).toNat).toUInt64) n =
          s.readBytes (S + (136 + (b + 1).toNat).toUInt64) n := by
        rw [hs2]
        exact (changes_writeBytes hS s (a := 184 + 2 * b.toNat) (bs := [x >>> 4, x &&& 15])
          (by unfold SCRATCH; simp; omega)).readBytes_scratch hS (by unfold SCRATCH; rw [hb1]; omega)
          (fun k h1 h2 hw => by simp at hw; rw [hb1] at h2; omega)
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, readBytes_add, hA2, hnext, hd3, hrest]
      show _ = nib (s.readU8 (S + (136 + b.toNat).toUInt64) ::
        s.readBytes (S + (136 + b.toNat).toUInt64 + 1) n)
      rw [hnode]; rfl
    · exact (hc2.trans hc3).mono fun k hk => by rw [hb1] at hk; simp at hk; omega

theorem len1_toNat : LEN1_64.toNat = 32 := rfl

/-- Algorithm 8, lines 2 to 4: `checksum S i acc` adds `w − 1 − digit` for the digits from `i`
to `len1 − 1`, and reads only. -/
theorem checksum_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) :
    ∀ (n : Nat) (i acc : UInt64) (s : SvmState), LEN1_64.toNat - i.toNat = n →
    (∀ d ∈ s.readBytes (S + (184 + i.toNat).toUInt64) n, d.toNat ≤ 15) →
    acc.toNat + 15 * n < 2 ^ 64 →
    ∃ v : UInt64, checksum S i acc s = .ok v s ∧
      v.toNat = acc.toNat + ((s.readBytes (S + (184 + i.toNat).toUInt64) n).map
        fun d => 15 - d.toNat).sum
  | 0, i, acc, s, hn, _, _ => by
    rw [len1_toNat] at hn
    have hi : ¬ i < LEN1_64 := by
      intro h; have := UInt64.lt_iff_toNat_lt.mp h; rw [len1_toNat] at this; omega
    rw [checksum, dite_neg' hi]
    exact ⟨acc, rfl, by simp [SvmState.readBytes]⟩
  | n + 1, i, acc, s, hn, hd, hacc => by
    rw [len1_toNat] at hn
    have hi : i < LEN1_64 := by
      apply UInt64.lt_iff_toNat_lt.mpr; rw [len1_toNat]; omega
    have hi1 : (i + 1).toNat = i.toNat + 1 := LeanSVM.Loop.toNat_succ_of_lt hi
    have eload : S + Scratch.digits + i = S + (184 + i.toNat).toUInt64 := addr_norm S 184 i
    have hnext : S + (184 + i.toNat).toUInt64 + 1 = S + (184 + (i + 1).toNat).toUInt64 := by
      rw [UInt64.add_assoc, hi1]; congr 1
      apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, Nat.toUInt64]; omega
    let d := s.readU8 (S + (184 + i.toNat).toUInt64)
    have hsplit : s.readBytes (S + (184 + i.toNat).toUInt64) (n + 1) =
        d :: s.readBytes (S + (184 + (i + 1).toNat).toUInt64) n := by
      rw [← hnext]; rfl
    rw [hsplit] at hd
    have hd0 : d.toNat ≤ 15 := hd d (List.mem_cons_self ..)
    have hdr : ∀ e ∈ s.readBytes (S + (184 + (i + 1).toNat).toUInt64) n, e.toNat ≤ 15 :=
      fun e he => hd e (List.mem_cons_of_mem _ he)
    let acc' := acc + CHAIN_END - d.toUInt64
    have hacc' : acc'.toNat = acc.toNat + (15 - d.toNat) := by
      show (acc + CHAIN_END - d.toUInt64).toNat = _
      rw [UInt64.toNat_sub_of_le, UInt64.toNat_add, chainEnd_toNat, Nat.mod_eq_of_lt (by omega)]
      · simp; omega
      · apply UInt64.le_iff_toNat_le.mpr
        rw [UInt64.toNat_add, chainEnd_toNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
    obtain ⟨v, hv, hvv⟩ := checksum_spec hS n (i + 1) acc' s (by rw [len1_toNat, hi1]; omega) hdr
      (by rw [hacc']; omega)
    refine ⟨v, ?_, ?_⟩
    · rw [checksum, dite_pos' hi]
      simp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8, eload]
      exact hv
    · rw [hvv, hacc', hsplit]
      simp only [List.map_cons, List.sum_cons]
      omega

/-! ### All chains -/

/-- The prefix survives any step that changes neither it nor slice descriptor 0. -/
theorem PrefixHolds.frame {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) {s s' : SvmState}
    {seed : Bytes} {a : Adrs} {W : Nat → Prop} (hP : PrefixHolds s S seed a)
    (hch : Changes S W s s') (hw : ∀ k, W k → 86 ≤ k ∧ (k < 264 ∨ 280 ≤ k)) :
    PrefixHolds s' S seed a := by
  obtain ⟨hpre, hd0, hl0⟩ := hP
  have hS0 : S + (0 : Nat).toUInt64 = S := by simp [Nat.toUInt64]
  refine ⟨?_, ?_, ?_⟩
  · have := hch.readBytes_scratch hS (a := 0) (n := 86) (by decide)
      (fun k h1 h2 hk => by have := hw k hk; omega)
    rw [hS0] at this; rw [this, hpre]
  · exact (hch.readU64_scratch hS (a := 264) (by decide)
      (fun k h1 h2 hk => by have := hw k hk; omega)).trans hd0
  · exact (hch.readU64_scratch hS (a := 272) (by decide)
      (fun k h1 h2 hk => by have := hw k hk; omega)).trans hl0

theorem len_toNat : LEN64.toNat = 35 := rfl

/-- Offsets `chainAll` may change: the chain and hash addresses, the hash steps, the chain ends
from slot `i` on. -/
def ChainAllScratch (i : Nat) (k : Nat) : Prop :=
  (78 ≤ k ∧ k < 86) ∨ HashScratch k ∨ (360 + 16 * i ≤ k ∧ k < 920)

/-- Algorithm 8, lines 8 to 13: from chain `i` on, copy each signature value into its slot of
`ends` and chain it from its digit to `w − 1`, with the chain address set to its index. -/
theorem chainAll_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) (hal : S.toNat % 8 = 0)
    {seed : Bytes} {sig : UInt64} (hsigw : sig.toNat + 560 ≤ 2 ^ 64)
    (hsig : sig.toNat + 560 ≤ S.toNat ∨ S.toNat + SCRATCH ≤ sig.toNat)
    (A : Adrs) (D : Nat → Nat) (X : Nat → Bytes) :
    ∀ (n : Nat) (i : UInt64) (s : SvmState) (w2 w3 : Nat), LEN64.toNat - i.toNat = n →
    PrefixHolds s S seed { A with word2 := w2, word3 := w3 } →
    (∀ k, i.toNat ≤ k → k < 35 → (s.readU8 (S + (184 + k).toUInt64)).toNat = D k ∧ D k ≤ 15) →
    (∀ k, i.toNat ≤ k → k < 35 → s.readBytes (sig + (16 * k).toUInt64) 16 = X k) →
    ∃ s', chainAll S sig i s = .ok () s' ∧
      s'.readBytes (S + (360 + 16 * i.toNat).toUInt64) (16 * n) =
        ((List.range' i.toNat n).map fun k =>
          SlhDsa.chain SHA2_128s (X k) (D k) (15 - D k) seed { A with word2 := k }).flatten ∧
      (∃ w2 w3, PrefixHolds s' S seed { A with word2 := w2, word3 := w3 }) ∧
      Changes S (ChainAllScratch i.toNat) s s'
  | 0, i, s, w2, w3, hn, hP, _, _ => by
    rw [len_toNat] at hn
    have hi : ¬ i < LEN64 := by
      intro h; have := UInt64.lt_iff_toNat_lt.mp h; rw [len_toNat] at this; omega
    rw [chainAll, dite_neg' hi]
    exact ⟨s, rfl, by simp [SvmState.readBytes], ⟨w2, w3, hP⟩, Changes.refl _ _ _⟩
  | n + 1, i, s, w2, w3, hn, hP, hD, hX => by
    rw [len_toNat] at hn
    have hi : i < LEN64 := by
      apply UInt64.lt_iff_toNat_lt.mpr; rw [len_toNat]; omega
    have hi1 : (i + 1).toNat = i.toNat + 1 := LeanSVM.Loop.toNat_succ_of_lt hi
    -- the slot and the signature value, as offsets
    let o : UInt64 := Scratch.ends + i * N64
    have ho : o.toNat = 360 + 16 * i.toNat := by
      show (360 + i * 16 : UInt64).toNat = _; simp [UInt64.toNat_add, UInt64.toNat_mul]; omega
    have hoOk : OutOk o := ⟨by omega, by unfold SCRATCH; omega, Or.inr (by omega)⟩
    have eslot : S + Scratch.ends + i * N64 = S + o := UInt64.add_assoc _ _ _
    have hsrc : sig + i * N64 = sig + (16 * i.toNat).toUInt64 := by
      congr 1; apply UInt64.toNat_inj.mp; simp [N64, UInt64.toNat_mul, Nat.toUInt64]; omega
    have hsrcN : (sig + (16 * i.toNat).toUInt64).toNat = sig.toNat + 16 * i.toNat := by
      rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
    have hso := scratch_add_toNat hS (o := o) (by rw [ho]; unfold SCRATCH; omega)
    obtain ⟨s1, h1, hv1, hc1⟩ := copy16_at hS (s := s) (o := o) (by rw [ho]; unfold SCRATCH; omega)
      (sig + (16 * i.toNat).toUInt64) (by omega) (by rw [ho, hsrcN]; unfold SCRATCH at hsig; omega)
    have hP1 := PrefixHolds.frame hS hP hc1 (fun k hk => by omega)
    obtain ⟨s2, h2, hP2, hc2⟩ := setWord2_spec hS hP1 i
    -- the digit
    have edig : S + Scratch.digits + i = S + (184 + i.toNat).toUInt64 := addr_norm S 184 i
    have hc12 := hc1.trans hc2
    have hdig2 : s2.readU8 (S + (184 + i.toNat).toUInt64) = s.readU8 (S + (184 + i.toNat).toUInt64) := by
      have := hc12.readBytes_scratch hS (a := 184 + i.toNat) (n := 1) (by unfold SCRATCH; omega)
        (fun k h1 h2 hk => by omega)
      simpa [SvmState.readBytes] using this
    obtain ⟨hDi, hDle⟩ := hD i.toNat (Nat.le_refl _) (by omega)
    let d := s2.readU8 (S + (184 + i.toNat).toUInt64)
    have hd : d.toUInt64.toNat = D i.toNat := by
      show (s2.readU8 _).toUInt64.toNat = _; rw [hdig2]; simpa using hDi
    obtain ⟨s3, h3, hv3, ⟨w, hP3⟩, hc3⟩ := chain_spec hS hal hoOk (by omega) (15 - D i.toNat)
      d.toUInt64 s2 _ (by rw [chainEnd_toNat, hd]) hP2
    -- the remaining chains
    have hc123 := hc12.trans hc3
    have hD3 : ∀ k, (i + 1).toNat ≤ k → k < 35 →
        (s3.readU8 (S + (184 + k).toUInt64)).toNat = D k ∧ D k ≤ 15 := by
      intro k hk1 hk2
      have := hc123.readBytes_scratch hS (a := 184 + k) (n := 1) (by unfold SCRATCH; omega)
        (fun k' h1 h2 hk => by unfold ChainScratch HashScratch at hk; omega)
      simp only [SvmState.readBytes, List.cons.injEq, and_true] at this
      rw [this]; exact hD k (by omega) hk2
    have hX3 : ∀ k, (i + 1).toNat ≤ k → k < 35 → s3.readBytes (sig + (16 * k).toUInt64) 16 = X k := by
      intro k hk1 hk2
      have hkN : (sig + (16 * k).toUInt64).toNat = sig.toNat + 16 * k := by
        rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
      rw [hc123.readBytes_outside (by omega) (by rw [hkN]; unfold SCRATCH at *; omega)]
      exact hX k (by omega) hk2
    obtain ⟨s4, h4, hv4, hP4, hc4⟩ := chainAll_spec hS hal hsigw hsig A D X n (i + 1) s3 i.toNat w
      (by rw [len_toNat, hi1]; omega) hP3 hD3 hX3
    refine ⟨s4, ?_, ?_, hP4, ?_⟩
    · rw [chainAll, dite_pos' hi]
      simp only [Bind.bind, SolanaM.bind, eslot, hsrc, h1, h2, loadU8, rawLoadU8, edig]
      rw [show (s2.readU8 (S + (184 + i.toNat).toUInt64)).toUInt64 = d.toUInt64 from rfl, h3]
      exact h4
    · -- this slot's chain, then the rest
      have hslot : S + (360 + 16 * i.toNat).toUInt64 = S + o := by
        congr 1; apply UInt64.toNat_inj.mp; rw [ho]; simp [Nat.toUInt64]; omega
      have hnext : S + o + (16 : Nat).toUInt64 = S + (360 + 16 * (i + 1).toNat).toUInt64 := by
        rw [UInt64.add_assoc, hi1]; congr 1
        apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, Nat.toUInt64]; rw [ho]; omega
      have hfirst : s4.readBytes (S + o) 16 = s3.readBytes (S + o) 16 := by
        have := hc4.readBytes_scratch hS (a := o.toNat) (n := 16) (by rw [ho]; unfold SCRATCH; omega)
          (fun k h1 h2 hk => by unfold ChainAllScratch HashScratch at hk; rw [hi1] at hk; omega)
        rwa [show S + o.toNat.toUInt64 = S + o by simp [Nat.toUInt64]] at this
      have hv2 : s2.readBytes (S + o) 16 = X i.toNat := by
        have := hc2.readBytes_scratch hS (a := o.toNat) (n := 16) (by rw [ho]; unfold SCRATCH; omega)
          (fun k h1 h2 hk => by omega)
        rw [show S + o.toNat.toUInt64 = S + o by simp [Nat.toUInt64]] at this
        rw [this, hv1, hX i.toNat (Nat.le_refl _) (by omega)]
      rw [hslot, show 16 * (n + 1) = 16 + 16 * n by omega, readBytes_add, hfirst, hv3, hv2, hd, hnext,
        hv4, hi1, List.range'_succ, List.map_cons, List.flatten_cons]
      rfl
    · exact (hc123.trans hc4).mono fun k hk => by
        unfold ChainAllScratch ChainScratch HashScratch at *; rw [hi1] at hk; omega

/-! ### Algorithm 8 -/

theorem u64_nibble (v : UInt64) (k : UInt64) (hk : k.toNat < 64) :
    ((v >>> k) &&& 15).toUInt8.toNat = v.toNat / 2 ^ k.toNat % 16 := by
  have h1 : ((v >>> k) &&& 15).toNat = v.toNat / 2 ^ k.toNat % 16 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk,
      show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
  rw [UInt64.toNat_toUInt8, h1]; exact Nat.mod_eq_of_lt (by omega)

theorem u64_low_nibble (v : UInt64) : (v &&& 15).toUInt8.toNat = v.toNat % 16 := by
  have h1 : (v &&& 15).toNat = v.toNat % 16 := by
    rw [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [UInt64.toNat_toUInt8, h1]; exact Nat.mod_eq_of_lt (by omega)

/-- Lines 1 to 7 of Algorithm 8: the digits the program leaves in `digits`. -/
theorem digits_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) (s : SvmState) :
    ∃ s1 v, messageDigits S 0 s = .ok () s1 ∧ checksum S 0 0 s1 = .ok v s1 ∧
      ((s1.writeBytes (S + (216 : Nat).toUInt64)
          [(v >>> 8 &&& 15).toUInt8, (v >>> 4 &&& 15).toUInt8, (v &&& 15).toUInt8]).readBytes
          (S + (184 : Nat).toUInt64) 35).map UInt8.toNat =
        wotsDigits SHA2_128s (s.readBytes (S + (136 : Nat).toUInt64) 16) ∧
      Changes S (fun k => 184 ≤ k ∧ k < 216) s s1 := by
  obtain ⟨s1, h1, hd1, hc1⟩ := messageDigits_spec hS 16 0 s rfl
  have hd1' : s1.readBytes (S + (184 : Nat).toUInt64) 32 = nib (s.readBytes (S + (136 : Nat).toUInt64) 16) := by
    simpa using hd1
  obtain ⟨v, hv, hvv⟩ := checksum_spec hS 32 0 0 s1 rfl
    (by simp only [UInt64.toNat_zero, Nat.add_zero]; rw [hd1']; exact nib_le _) (by decide)
  refine ⟨s1, v, h1, hv, ?_, hc1⟩
  simp only [UInt64.toNat_zero, Nat.add_zero, Nat.zero_add] at hvv
  rw [hd1'] at hvv
  have hsplit := readBytes_add (s1.writeBytes (S + (216 : Nat).toUInt64)
    [(v >>> 8 &&& 15).toUInt8, (v >>> 4 &&& 15).toUInt8, (v &&& 15).toUInt8]) (S + (184 : Nat).toUInt64) 32 3
  rw [show 32 + 3 = 35 from rfl] at hsplit
  have hw := changes_writeBytes hS s1 (a := 216)
    (bs := [(v >>> 8 &&& 15).toUInt8, (v >>> 4 &&& 15).toUInt8, (v &&& 15).toUInt8])
    (by unfold SCRATCH; simp)
  have h3 : (s1.writeBytes (S + (216 : Nat).toUInt64)
      [(v >>> 8 &&& 15).toUInt8, (v >>> 4 &&& 15).toUInt8, (v &&& 15).toUInt8]).readBytes
      (S + (216 : Nat).toUInt64) 3 =
      [(v >>> 8 &&& 15).toUInt8, (v >>> 4 &&& 15).toUInt8, (v &&& 15).toUInt8] :=
    readBytes_writeBytes_scratch hS s1 (a := 216) (by unfold SCRATCH; simp)
  rw [hsplit, hw.readBytes_scratch hS (a := 184) (n := 32) (by decide) (fun k h1 h2 hk => by simp at hk; omega),
    hd1', show S + (184 : Nat).toUInt64 + (32 : Nat).toUInt64 = S + (216 : Nat).toUInt64 by
      rw [UInt64.add_assoc]; rfl,
    h3, wotsDigits_eq _ (by simp [readBytes_length]), ← hvv]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [u64_nibble v 8 (by decide), u64_nibble v 4 (by decide), u64_low_nibble]
  rfl

/-- Offsets `wotsPkFromSig` may change. -/
def WotsScratch (k : Nat) : Prop :=
  (73 ≤ k ∧ k < 86) ∨ HashScratch k ∨ (120 ≤ k ∧ k < 136) ∨ (184 ≤ k ∧ k < 219) ∨
    (360 ≤ k ∧ k < 920)

theorem wotsDigits_le (M : Bytes) (hM : M.length = 16) : ∀ d ∈ wotsDigits SHA2_128s M, d ≤ 15 := by
  rw [wotsDigits_eq M hM]
  intro d hd
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with ⟨x, hx, rfl⟩ | rfl | rfl | rfl
  · exact nib_le M x hx
  all_goals omega

/-- Algorithm 8, `wots_pkFromSig(sig, M, PK.seed, ADRS)`, with `M` the 16 bytes of `node` and
`sig` the 560 bytes at `sig`: the WOTS+ public key lands in `cur`. -/
theorem wotsPkFromSig_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) (hal : S.toNat % 8 = 0)
    {seed : Bytes} {sig : UInt64} (hsigw : sig.toNat + 560 ≤ 2 ^ 64)
    (hsig : sig.toNat + 560 ≤ S.toNat ∨ S.toNat + SCRATCH ≤ sig.toNat)
    {s : SvmState} {A : Adrs} (hP : PrefixHolds s S seed A) (keypair : UInt64)
    (hk : keypair.toNat = A.keypair) :
    ∃ s', wotsPkFromSig S sig keypair s = .ok () s' ∧
      s'.readBytes (S + 120) 16 = SlhDsa.wotsPkFromSig SHA2_128s (s.readBytes sig 560)
        (s.readBytes (S + 136) 16) seed A ∧
      PrefixHolds s' S seed { A.setTypeAndClear WOTS_PK with keypair := A.keypair } ∧
      Changes S WotsScratch s s' := by
  obtain ⟨s1, v, h1, hcs, hdig, hc1⟩ := digits_spec hS s
  let bs := [(v >>> 8 &&& 15).toUInt8, (v >>> 4 &&& 15).toUInt8, (v &&& 15).toUInt8]
  let s2 := s1.writeBytes (S + (216 : Nat).toUInt64) bs
  have hc2 := changes_writeBytes hS s1 (a := 216) (bs := bs) (by unfold SCRATCH; simp [bs])
  have hc12 := hc1.trans hc2
  have hP2 := PrefixHolds.frame hS hP hc12 (fun k hk => by simp [bs] at hk; omega)
  -- the digits, as `chainAll` reads them
  let M := s.readBytes (S + 136) 16
  have hM : M = s.readBytes (S + (136 : Nat).toUInt64) 16 := rfl
  let D : Nat → Nat := fun k => (wotsDigits SHA2_128s M).getD k 0
  have hdigM : (s2.readBytes (S + (184 : Nat).toUInt64) 35).map UInt8.toNat = wotsDigits SHA2_128s M :=
    hdig
  have hD : ∀ k, (0 : UInt64).toNat ≤ k → k < 35 →
      (s2.readU8 (S + (184 + k).toUInt64)).toNat = D k ∧ D k ≤ 15 := by
    intro k _ hk
    have hlen : (wotsDigits SHA2_128s M).length = 35 := by
      rw [← hdigM]; simp [readBytes_length]
    have hget : D k = (wotsDigits SHA2_128s M)[k]'(by omega) := by
      simp only [D, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show k < (wotsDigits SHA2_128s M).length by rw [hlen]; exact hk),
        Option.getD_some]
    refine ⟨?_, by rw [hget]; exact wotsDigits_le M (by simp [M, readBytes_length]) _ (List.getElem_mem _)⟩
    rw [hget]
    simp only [← hdigM, List.getElem_map, readBytes_getElem, toUInt64_add, UInt64.add_assoc]
  let X : Nat → Bytes := fun k => s.readBytes (sig + (16 * k).toUInt64) 16
  have hX : ∀ k, (0 : UInt64).toNat ≤ k → k < 35 → s2.readBytes (sig + (16 * k).toUInt64) 16 = X k := by
    intro k _ hk
    have hkN : (sig + (16 * k).toUInt64).toNat = sig.toNat + 16 * k := by
      rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
    exact hc12.readBytes_outside (by omega) (by rw [hkN]; unfold SCRATCH at *; omega)
  obtain ⟨s3, h3, hv3, ⟨w2, w3, hP3⟩, hc3⟩ := chainAll_spec hS hal hsigw hsig A D X 35 0 s2
    A.word2 A.word3 rfl hP2 hD hX
  obtain ⟨s4, h4, hP4, hc4⟩ := setTypeAndClear_spec hS hP3 .wotsPk
  obtain ⟨s5, h5, hP5, hc5⟩ := setKeyPairAddress_spec hS hP4 keypair
  obtain ⟨s6, h6, hv6, hP6, hc6⟩ := tweak1_at hS hal hP5 (o := 120) ⟨by decide, by decide, Or.inl (by decide)⟩
    (S + Scratch.ends) WOTS_SIG_BYTES
    (by rw [scratch_add_toNat hS (o := Scratch.ends) (by decide), show Scratch.ends.toNat = 360 from rfl,
      show WOTS_SIG_BYTES.toNat = 560 from rfl]; unfold SCRATCH at hS; omega)
    (by rw [scratch_add_toNat hS (o := Scratch.ends) (by decide), show Scratch.ends.toNat = 360 from rfl]
        ; omega)
  refine ⟨s6, ?_, ?_, ?_, ?_⟩
  · -- the run
    have eA0 : S + Scratch.digits + LEN1_64 = S + (216 : Nat).toUInt64 := by
      rw [UInt64.add_assoc]; rfl
    have eA1 : S + Scratch.digits + (LEN1_64 + 1) =
        S + (216 : Nat).toUInt64 + (1 : Nat).toUInt64 := by
      rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
    have eA2 : S + Scratch.digits + (LEN1_64 + 2) =
        S + (216 : Nat).toUInt64 + (1 : Nat).toUInt64 + (1 : Nat).toUInt64 := by
      rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc]; rfl
    have hw3 : ((s1.writeBytes (S + (216 : Nat).toUInt64) [(v >>> 8 &&& 15).toUInt8]).writeBytes
        (S + (216 : Nat).toUInt64 + (1 : Nat).toUInt64) [(v >>> 4 &&& 15).toUInt8]).writeBytes
        (S + (216 : Nat).toUInt64 + (1 : Nat).toUInt64 + (1 : Nat).toUInt64)
        [(v &&& 15).toUInt8] = s2 := by
      show _ = s1.writeBytes _ ([(v >>> 8 &&& 15).toUInt8] ++ ([(v >>> 4 &&& 15).toUInt8] ++ [(v &&& 15).toUInt8]))
      rw [writeBytes_append, writeBytes_append]; rfl
    rw [SlhDsaProgram.wotsPkFromSig]
    simp only [Bind.bind, SolanaM.bind, h1, hcs, storeU8_run, eA0, eA1, eA2, hw3, h3, h4, h5]
    exact h6
  · -- the public key
    have hends : s5.readBytes (S + Scratch.ends) 560 = s3.readBytes (S + Scratch.ends) 560 := by
      have := (hc4.trans hc5).readBytes_scratch hS (a := 360) (n := 560) (by decide)
        (fun k h1 h2 hk => by omega)
      exact this
    rw [show (120 : UInt64) = 120 from rfl] at hv6
    rw [hv6, show WOTS_SIG_BYTES.toNat = 560 from rfl, hends]
    have hv3' : s3.readBytes (S + Scratch.ends) 560 = _ := hv3
    rw [hv3']
    simp only [SlhDsa.wotsPkFromSig, show SHA2_128s.n = 16 from rfl, show SHA2_128s.w - 1 = 15 from rfl]
    rw [show s.readBytes sig 560 = s.readBytes sig (16 * 35) from rfl,
      chunks_readBytes s sig 16 35 (by decide), zipIdx_map_range, List.map_map]
    simp only [AdrsType.spec, hk, UInt64.toNat_zero, List.range_eq_range']
    rfl
  · rw [hk] at hP6; exact hP6
  · exact (((hc12.trans hc3).trans hc4).trans (hc5.trans hc6)).mono fun k hk => by
      unfold WotsScratch ChainAllScratch HashScratch at *; simp [bs] at hk; omega

end SlhDsaProof
