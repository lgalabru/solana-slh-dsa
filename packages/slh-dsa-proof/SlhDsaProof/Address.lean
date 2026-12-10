import SlhDsaProof.Store
import SlhDsaProof.Hash

/-!
# Layer 2: the address setters

The compressed address `ADRSc` lives at scratch offsets 64 to 85, inside the hash prefix. Each
setter writes one field (FIPS 205, Table 3) and leaves every other byte; in terms of the prefix,
it moves `PrefixHolds s S seed a` to `PrefixHolds s' S seed a'` with `a'` the record update the
specification makes.
-/

open LeanSVM LeanSVM.Verify SlhDsa SlhDsaProgram

-- One lemma list serves every field's goal, and each goal uses a different subset of it.
set_option linter.unusedSimpArgs false

namespace SlhDsaProof

theorem toByte_take {x n k : Nat} (h : n ≤ k) : (toByte x n).take k = toByte x n :=
  List.take_of_length_le (by rw [toByte_length]; exact h)

theorem toByte_drop {x n k : Nat} (h : n ≤ k) : (toByte x n).drop k = [] :=
  List.drop_eq_nil_of_le (by rw [toByte_length]; exact h)

theorem toByte_one_tail (x : Nat) : (toByte x 1).tail = [] := by simp [toByte]

theorem compress_length (a : Adrs) : a.compress.length = 22 := by
  simp [Adrs.compress, toByte_length]

/-- The prefix with field bytes `v` written at offset `o` of the compressed address. -/
theorem prefixHolds_write {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) {s s' : SvmState}
    {seed : Bytes} {a a' : Adrs} {o m : Nat} {v : List UInt8}
    (hP : PrefixHolds s S seed a) (hom : o + m ≤ 22)
    (hch : Changes S (fun k => 64 + o ≤ k ∧ k < 64 + o + m) s s')
    (hv : s'.readBytes (S + (64 + o).toUInt64) m = v)
    (ha' : a.compress.take o ++ v ++ a.compress.drop (o + m) = a'.compress) :
    PrefixHolds s' S seed a' := by
  obtain ⟨hpre, hd0, hl0⟩ := hP
  have hS0 : S + (0 : Nat).toUInt64 = S := by simp [Nat.toUInt64]
  have hseed : seed.length = 16 := by
    have := congrArg List.length hpre
    simp [readBytes_length, toByte_length, compress_length] at this; omega
  refine ⟨?_, ?_, ?_⟩
  · have hsp := readBytes_splice hS (a := 0) (n := 86) (o := 64 + o) (m := m) (by omega) (by omega)
      (by decide) hch hv
    rw [hS0] at hsp
    rw [hsp, hpre]
    generalize hP' : seed ++ toByte 0 48 = P
    have hPlen : P.length = 64 := by rw [← hP']; simp [hseed, toByte_length]
    rw [Nat.sub_zero, show 64 + o = P.length + o by omega,
      show P.length + o + m = P.length + (o + m) by omega, List.take_append, List.drop_append,
      ← ha']
    simp only [List.take_of_length_le (by omega : P.length ≤ P.length + o), List.append_assoc]
    rw [List.drop_eq_nil_of_le (by omega : P.length ≤ P.length + (o + m)), List.nil_append,
      show P.length + (o + m) - P.length = o + m by omega, show P.length + o - P.length = o by omega]
  · exact (hch.readU64_scratch hS (a := 264) (by decide) (fun k h1 h2 hw => by omega)).trans hd0
  · exact (hch.readU64_scratch hS (a := 272) (by decide) (fun k h1 h2 hw => by omega)).trans hl0

/-- The address of scratch offset `k`, in the forms the program writes it. -/
theorem adrs_addr (S : UInt64) (k : Nat) :
    S + ADRS + k.toUInt64 = S + (64 + k).toUInt64 := by
  rw [UInt64.add_assoc]; congr 1
  apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, Nat.toUInt64]

/-- A setter's write: `bs` at offset `o` of the compressed address. -/
theorem prefixHolds_writeBytes {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) {s : SvmState}
    {seed : Bytes} {a a' : Adrs} {o : Nat} {bs : List UInt8}
    (hP : PrefixHolds s S seed a) (hom : o + bs.length ≤ 22)
    (ha' : a.compress.take o ++ bs ++ a.compress.drop (o + bs.length) = a'.compress) :
    PrefixHolds (s.writeBytes (S + (64 + o).toUInt64) bs) S seed a' ∧
      Changes S (fun k => 64 + o ≤ k ∧ k < 64 + o + bs.length) s
        (s.writeBytes (S + (64 + o).toUInt64) bs) := by
  have hch := changes_writeBytes hS s (a := 64 + o) (bs := bs) (by unfold SCRATCH; omega)
  exact ⟨prefixHolds_write hS hP hom hch (readBytes_writeBytes_scratch hS s (by unfold SCRATCH; omega)) ha',
    hch⟩

/-- `setLayerAddress`: `ADRS.setLayerAddress(l)`. -/
theorem setLayerAddress_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) {s : SvmState}
    {seed : Bytes} {a : Adrs} (hP : PrefixHolds s S seed a) (l : UInt64) :
    ∃ s', setLayerAddress S l s = .ok () s' ∧ PrefixHolds s' S seed { a with layer := l.toNat } ∧
      Changes S (fun k => 64 ≤ k ∧ k < 65) s s' := by
  have e : S + ADRS + 0 = S + (64 + 0 : Nat).toUInt64 := adrs_addr S 0
  have h := prefixHolds_writeBytes hS (o := 0) (bs := [l.toUInt8]) (a' := { a with layer := l.toNat })
    hP (by simp) (by
      rw [← toByte_one]
      simp (disch := omega) [Adrs.compress, List.take_append, List.drop_append, toByte_length,
        toByte_take, toByte_drop, toByte_one_tail])
  exact ⟨_, by rw [setLayerAddress, storeU8_run, e], h.1, h.2.mono fun k hk => by omega⟩

/-- `setTreeAddress`: `ADRS.setTreeAddress(t)`. -/
theorem setTreeAddress_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) {s : SvmState}
    {seed : Bytes} {a : Adrs} (hP : PrefixHolds s S seed a) (t : UInt64) :
    ∃ s', setTreeAddress S t s = .ok () s' ∧ PrefixHolds s' S seed { a with tree := t.toNat } ∧
      Changes S (fun k => 65 ≤ k ∧ k < 73) s s' := by
  have e : S + ADRS + 1 = S + (64 + 1 : Nat).toUInt64 := adrs_addr S 1
  have h := prefixHolds_writeBytes hS (o := 1) (bs := toByte t.toNat 8)
    (a' := { a with tree := t.toNat }) hP (by simp [toByte_length]) (by
      simp (disch := omega) [Adrs.compress, List.take_append, List.drop_append, toByte_length,
        toByte_take, toByte_drop, toByte_one_tail])
  refine ⟨_, by rw [setTreeAddress, storeBe64_run, e], h.1, h.2.mono fun k hk => ?_⟩
  simp only [toByte_length] at hk; omega

/-- A 4-byte field at offset `o` of the compressed address (`keypair`, `word2`, `word3`). -/
private theorem setWord_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) {s : SvmState}
    {seed : Bytes} {a a' : Adrs} (hP : PrefixHolds s S seed a) (x : UInt64) (o : Nat)
    (ho : o + 4 ≤ 22)
    (ha' : a.compress.take o ++ toByte x.toNat 4 ++ a.compress.drop (o + 4) = a'.compress) :
    PrefixHolds (s.writeBytes (S + (64 + o).toUInt64) (toByte x.toNat 4)) S seed a' ∧
      Changes S (fun k => 64 + o ≤ k ∧ k < 64 + o + 4) s
        (s.writeBytes (S + (64 + o).toUInt64) (toByte x.toNat 4)) := by
  have h := prefixHolds_writeBytes hS (o := o) (bs := toByte x.toNat 4) hP
    (by simp [toByte_length]; omega) (by rw [toByte_length]; exact ha')
  rw [toByte_length] at h
  exact h

theorem setKeyPairAddress_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) {s : SvmState}
    {seed : Bytes} {a : Adrs} (hP : PrefixHolds s S seed a) (i : UInt64) :
    ∃ s', setKeyPairAddress S i s = .ok () s' ∧
      PrefixHolds s' S seed { a with keypair := i.toNat } ∧
      Changes S (fun k => 74 ≤ k ∧ k < 78) s s' := by
  have e : S + ADRS + 10 = S + (64 + 10 : Nat).toUInt64 := adrs_addr S 10
  have h := setWord_spec hS (a' := { a with keypair := i.toNat }) hP i 10 (by decide) (by
    simp (disch := omega) [Adrs.compress, List.take_append, List.drop_append, toByte_length,
      toByte_take, toByte_drop, toByte_one_tail])
  exact ⟨_, by rw [setKeyPairAddress, storeBe32_run, e], h.1, h.2.mono fun k hk => by omega⟩

/-- `setWord2`: `ADRS.setChainAddress(i)` or `ADRS.setTreeHeight(i)`. -/
theorem setWord2_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) {s : SvmState}
    {seed : Bytes} {a : Adrs} (hP : PrefixHolds s S seed a) (i : UInt64) :
    ∃ s', setWord2 S i s = .ok () s' ∧ PrefixHolds s' S seed { a with word2 := i.toNat } ∧
      Changes S (fun k => 78 ≤ k ∧ k < 82) s s' := by
  have e : S + ADRS + 14 = S + (64 + 14 : Nat).toUInt64 := adrs_addr S 14
  have h := setWord_spec hS (a' := { a with word2 := i.toNat }) hP i 14 (by decide) (by
    simp (disch := omega) [Adrs.compress, List.take_append, List.drop_append, toByte_length,
      toByte_take, toByte_drop, toByte_one_tail])
  exact ⟨_, by rw [setWord2, storeBe32_run, e], h.1, h.2.mono fun k hk => by omega⟩

/-- `setWord3`: `ADRS.setHashAddress(i)` or `ADRS.setTreeIndex(i)`. -/
theorem setWord3_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) {s : SvmState}
    {seed : Bytes} {a : Adrs} (hP : PrefixHolds s S seed a) (i : UInt64) :
    ∃ s', setWord3 S i s = .ok () s' ∧ PrefixHolds s' S seed { a with word3 := i.toNat } ∧
      Changes S (fun k => 82 ≤ k ∧ k < 86) s s' := by
  have e : S + ADRS + 18 = S + (64 + 18 : Nat).toUInt64 := adrs_addr S 18
  have h := setWord_spec hS (a' := { a with word3 := i.toNat }) hP i 18 (by decide) (by
    simp (disch := omega) [Adrs.compress, List.take_append, List.drop_append, toByte_length,
      toByte_take, toByte_drop, toByte_one_tail])
  exact ⟨_, by rw [setWord3, storeBe32_run, e], h.1, h.2.mono fun k hk => by omega⟩

/-- The FIPS 205 type code of an address type. -/
def _root_.SlhDsaProgram.AdrsType.spec : AdrsType → Nat
  | .wotsHash => WOTS_HASH | .wotsPk => WOTS_PK | .tree => TREE | .forsTree => FORS_TREE
  | .forsRoots => FORS_ROOTS

theorem _root_.SlhDsaProgram.AdrsType.code_toByte (y : AdrsType) : toByte y.spec 1 = [y.code] := by
  cases y <;> decide

/-- `setTypeAndClear`: `ADRS.setTypeAndClear(Y)`. -/
theorem setTypeAndClear_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) {s : SvmState}
    {seed : Bytes} {a : Adrs} (hP : PrefixHolds s S seed a) (y : AdrsType) :
    ∃ s', setTypeAndClear S y s = .ok () s' ∧
      PrefixHolds s' S seed (a.setTypeAndClear y.spec) ∧
      Changes S (fun k => 73 ≤ k ∧ k < 86) s s' := by
  have e9 : S + ADRS + 9 = S + (64 + 9 : Nat).toUInt64 := adrs_addr S 9
  have e10 : S + ADRS + 10 = S + (64 + 10 : Nat).toUInt64 := adrs_addr S 10
  have e14 : S + ADRS + 14 = S + (64 + 14 : Nat).toUInt64 := adrs_addr S 14
  have h1 := prefixHolds_writeBytes hS (o := 9) (bs := [y.code]) (a' := { a with type := y.spec })
    hP (by simp) (by
      rw [← AdrsType.code_toByte]
      simp (disch := omega) [Adrs.compress, List.take_append, List.drop_append, toByte_length,
        toByte_take, toByte_drop, toByte_one_tail])
  have h2 := prefixHolds_writeBytes hS (o := 10) (bs := [0, 0, 0, 0])
    (a' := { a with type := y.spec, keypair := 0 }) h1.1 (by decide) (by
      rw [show ([0, 0, 0, 0] : List UInt8) = toByte 0 4 by decide]
      simp (disch := omega) [Adrs.compress, List.take_append, List.drop_append, toByte_length,
        toByte_take, toByte_drop, toByte_one_tail])
  have h3 := prefixHolds_writeBytes hS (o := 14) (bs := [0, 0, 0, 0, 0, 0, 0, 0])
    (a' := a.setTypeAndClear y.spec) h2.1 (by decide) (by
      rw [show ([0, 0, 0, 0, 0, 0, 0, 0] : List UInt8) = toByte 0 4 ++ toByte 0 4 by decide]
      simp (disch := omega) [Adrs.compress, Adrs.setTypeAndClear, List.take_append,
        List.drop_append, toByte_length, toByte_take, toByte_drop, toByte_one_tail])
  refine ⟨_, ?_, h3.1, ((h1.2.trans h2.2).trans h3.2).mono fun k hk => by simp at hk; omega⟩
  simp only [setTypeAndClear, Bind.bind, SolanaM.bind, storeU8_run, storeU32_zero_run,
    storeU64_zero_run, e9, e10, e14]

end SlhDsaProof
