import SlhDsaProof.Memory
import SlhDsaProgram
import SlhDsa.Spec

/-!
# Layer 1: the tweakable hashes

`tweak1` is FIPS 205's `F` and `T_ℓ`: `Trunc_n(SHA-256(PK.seed ‖ toByte(0, 48) ‖ ADRSc ‖ M))`,
`SlhDsa.thash` in the specification. The program keeps `PK.seed ‖ toByte(0, 48) ‖ ADRSc` in the
scratch prefix, with slice descriptor 0 pointing at it, and hashes `M` where it lies; `PrefixHolds`
states that arrangement. The theorem: from a state where it holds, `tweak1` writes `thash` of the
input to `out`, keeps the arrangement, and changes no other byte than the ones it names.
-/

open LeanSVM LeanSVM.Verify SlhDsa SlhDsaProgram

namespace SlhDsaProof

/-- The scratch prefix holds `PK.seed ‖ toByte(0, 48) ‖ ADRSc`, and slice descriptor 0 points at
it. -/
def PrefixHolds (s : SvmState) (scratch : Ptr) (seed : Bytes) (adrs : Adrs) : Prop :=
  s.readBytes scratch 86 = seed ++ toByte 0 48 ++ adrs.compress ∧
    s.readU64 (scratch + 264) = scratch ∧ s.readU64 (scratch + 272) = 86

example : Scratch.«prefix» = 0 ∧ Scratch.prefix_LEN = 86 ∧ Scratch.hash = 88 ∧
    Scratch.slices = 264 := by decide

/-! ### The helpers as state transitions -/

theorem copy16_run (s : SvmState) (dst src : Ptr) :
    copy16 dst src s = .ok () ((s.writeU64 dst (s.readU64 src)).writeU64 (dst + 8)
      ((s.writeU64 dst (s.readU64 src)).readU64 (src + 8))) := by
  simp [copy16, storeU64, loadU64, rawStoreU64, rawLoadU64, Bind.bind, SolanaM.bind]

theorem setSlice_run (s : SvmState) (scratch k p l : UInt64) :
    setSlice scratch k p l s = .ok () ((s.writeU64 (scratch + Scratch.slices + k * 16) p).writeU64
      (scratch + Scratch.slices + (k * 16 + 8)) l) := by
  simp [setSlice, Slices.set, storeU64, rawStoreU64, Bind.bind, SolanaM.bind]

theorem hashSlices_run (s : SvmState) (scratch n : UInt64) (hres : scratch + Scratch.hash ≠ 0)
    (hvals : scratch + Scratch.slices ≠ 0) (halign : scratch.toNat % 8 = 0) (hn : n ≤ 20000) :
    hashSlices scratch n s = .ok () (s.writeBytes (scratch + Scratch.hash)
      (Sha256.hash (s.readSliceVec (scratch + Scratch.slices) n.toNat))) := by
  have hal : ¬ (scratch.toNat + Scratch.slices.toNat) % 8 ≠ 0 := by
    show ¬ (scratch.toNat + 264) % 8 ≠ 0; omega
  have hn' : ¬ 20000 < n := UInt64.not_lt.mpr hn
  simp [hashSlices, Slices.sha256, LeanSVM.sha256, sysSha256, hres, hvals, hal, hn', Bind.bind,
    SolanaM.bind, SolanaM.require, SolanaM.pure]

/-! ### `tweak1` -/

/-- `F` and `T_ℓ`: from a state where the prefix holds, `tweak1 scratch out x xLen` writes
`thash` of the `xLen` bytes at `x` to the 16 bytes at `out`. It keeps the prefix, and changes only
slice descriptor 1, the hash output and `out`. `out` may be `x`, as in a WOTS+ chain. -/
theorem tweak1_spec (s : SvmState) (scratch out x xLen : UInt64) (seed : Bytes) (adrs : Adrs)
    (hP : PrefixHolds s scratch seed adrs)
    (hS : scratch.toNat + 920 < 2 ^ 64) (hal : scratch.toNat % 8 = 0)
    (hx : x.toNat + xLen.toNat ≤ 2 ^ 64)
    (hxD : x.toNat + xLen.toNat ≤ scratch.toNat + 280 ∨ scratch.toNat + 296 ≤ x.toNat)
    (ho : out.toNat + 16 ≤ 2 ^ 64)
    (hoS : scratch.toNat + 120 ≤ out.toNat)
    (hoD : out.toNat + 16 ≤ scratch.toNat + 264 ∨ scratch.toNat + 296 ≤ out.toNat) :
    ∃ s', tweak1 scratch out x xLen s = .ok () s' ∧
      s'.readBytes out 16 = thash SHA2_128s seed adrs (s.readBytes x xLen.toNat) ∧
      PrefixHolds s' scratch seed adrs ∧
      ∀ y : UInt64, (y.toNat < scratch.toNat + 88 ∨ scratch.toNat + 120 ≤ y.toNat) →
        (y.toNat < scratch.toNat + 280 ∨ scratch.toNat + 296 ≤ y.toNat) →
        (y.toNat < out.toNat ∨ out.toNat + 16 ≤ y.toNat) → s'.mem y = s.mem y := by
  obtain ⟨hpre, hd0, hl0⟩ := hP
  have hA : ∀ c : UInt64, c.toNat ≤ 920 → (scratch + c).toNat = scratch.toNat + c.toNat :=
    fun c hc => toNat_add_of_lt (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hout8 : (out + 8).toNat = out.toNat + 8 := toNat_add_of_lt (by rw [h8]; omega)
  -- the addresses the helpers compute
  have e280 : scratch + Scratch.slices + 1 * 16 = scratch + 280 := by
    show scratch + 264 + 1 * 16 = scratch + 280; rw [UInt64.add_assoc]; rfl
  have e288 : scratch + Scratch.slices + (1 * 16 + 8) = scratch + 288 := by
    show scratch + 264 + (1 * 16 + 8) = scratch + 288; rw [UInt64.add_assoc]; rfl
  have e96 : scratch + Scratch.hash + 8 = scratch + 96 := by
    show scratch + 88 + 8 = scratch + 96; rw [UInt64.add_assoc]; rfl
  have hres : scratch + Scratch.hash ≠ 0 := by
    intro h; have := congrArg UInt64.toNat h; rw [hA 88 (by decide)] at this; simp at this
  have hvals : scratch + Scratch.slices ≠ 0 := by
    intro h; have := congrArg UInt64.toNat h; rw [hA 264 (by decide)] at this; simp at this
  -- run the three steps
  let s1 := (s.writeU64 (scratch + 280) x).writeU64 (scratch + 288) xLen
  let digest := Sha256.hash (s1.readSliceVec (scratch + 264) 2)
  let s2 := s1.writeBytes (scratch + 88) digest
  let w0 := s2.readU64 (scratch + 88)
  let s3 := (s2.writeU64 out w0).writeU64 (out + 8) ((s2.writeU64 out w0).readU64 (scratch + 96))
  have hrun : tweak1 scratch out x xLen s = .ok () s3 := by
    simp only [tweak1, Bind.bind, SolanaM.bind, setSlice_run, e280, e288,
      hashSlices_run _ scratch 2 hres hvals hal (by decide), copy16_run, e96]
    rfl
  -- address arithmetic, without wrap-around
  have n88 : (scratch + 88).toNat = scratch.toNat + 88 := hA 88 (by decide)
  have n96 : (scratch + 96).toNat = scratch.toNat + 96 := hA 96 (by decide)
  have n264 : (scratch + 264).toNat = scratch.toNat + 264 := hA 264 (by decide)
  have n272 : (scratch + 272).toNat = scratch.toNat + 272 := hA 272 (by decide)
  have n280 : (scratch + 280).toNat = scratch.toNat + 280 := hA 280 (by decide)
  have n288 : (scratch + 288).toNat = scratch.toNat + 288 := hA 288 (by decide)
  have hdlen : digest.length = 32 := Sha256.hash_length _
  -- which bytes each step changes
  have f1 : ∀ y : UInt64, (y.toNat < scratch.toNat + 280 ∨ scratch.toNat + 296 ≤ y.toNat) →
      s1.mem y = s.mem y := by
    intro y hy
    show ((s.writeU64 (scratch + 280) x).writeU64 (scratch + 288) xLen).mem y = _
    rw [mem_writeU64_outside (by omega) (by omega), mem_writeU64_outside (by omega) (by omega)]
  have f2 : ∀ y : UInt64, (y.toNat < scratch.toNat + 88 ∨ scratch.toNat + 120 ≤ y.toNat) →
      s2.mem y = s1.mem y := by
    intro y hy
    exact mem_writeBytes_outside (by omega) (by omega)
  have f3 : ∀ y : UInt64, (y.toNat < out.toNat ∨ out.toNat + 16 ≤ y.toNat) →
      s3.mem y = s2.mem y := by
    intro y hy
    show ((s2.writeU64 out w0).writeU64 (out + 8) _).mem y = _
    rw [mem_writeU64_outside (by omega) (by omega), mem_writeU64_outside (by omega) (by omega)]
  -- what the hash reads: the prefix, then the input
  have hd0' : s1.readU64 (scratch + 264) = scratch := by
    exact (readU64_congr (by omega) (fun y h1 h2 => f1 y (by omega))).trans hd0
  have hl0' : s1.readU64 (scratch + 272) = 86 := by
    exact (readU64_congr (by omega) (fun y h1 h2 => f1 y (by omega))).trans hl0
  have hd1 : s1.readU64 (scratch + 280) = x := by
    show ((s.writeU64 (scratch + 280) x).writeU64 (scratch + 288) xLen).readU64 _ = x
    rw [readU64_congr (s2 := s.writeU64 (scratch + 280) x) (by omega)
      (fun y h1 h2 => mem_writeU64_outside (by omega) (by omega))]
    exact readU64_writeU64_same' _ _ _
  have hl1 : s1.readU64 (scratch + 288) = xLen := readU64_writeU64_same' _ _ _
  have hpre1 : s1.readBytes scratch 86 = s.readBytes scratch 86 :=
    readBytes_congr (by omega) (fun y h1 h2 => f1 y (by omega))
  have hx1 : s1.readBytes x xLen.toNat = s.readBytes x xLen.toNat :=
    readBytes_congr hx (fun y h1 h2 => f1 y (by omega))
  have hmsg : s1.readSliceVec (scratch + 264) 2 =
      seed ++ toByte 0 48 ++ adrs.compress ++ s.readBytes x xLen.toNat := by
    have e272 : scratch + 264 + 8 = scratch + 272 := by rw [UInt64.add_assoc]; rfl
    have e280' : scratch + 264 + 16 = scratch + 280 := by rw [UInt64.add_assoc]; rfl
    have e288'' : scratch + 280 + 8 = scratch + 288 := by rw [UInt64.add_assoc]; rfl
    simp only [SvmState.readSliceVec, e272, e280', e288'', hd0', hl0', hd1, hl1,
      List.append_nil]
    rw [show (86 : UInt64).toNat = 86 from rfl, hpre1, hpre, hx1]
  refine ⟨s3, hrun, ?_, ?_, ?_⟩
  · -- the 16 bytes at `out` are the first 16 of the digest
    have hfirst : s3.readBytes out 8 = s2.readBytes (scratch + 88) 8 := by
      show ((s2.writeU64 out w0).writeU64 (out + 8) _).readBytes out 8 = _
      rw [readBytes_congr (s2 := s2.writeU64 out w0) (by omega)
        (fun y h1 h2 => mem_writeU64_outside (by omega) (by omega))]
      exact readBytes_writeU64_readU64 _ _ _
    have hsecond : s3.readBytes (out + 8) 8 = s2.readBytes (scratch + 96) 8 := by
      show ((s2.writeU64 out w0).writeU64 (out + 8) _).readBytes (out + 8) 8 = _
      rw [readBytes_writeU64_readU64]
      exact readBytes_congr (by omega) (fun y h1 h2 => mem_writeU64_outside (by omega) (by omega))
    have hsplit : s3.readBytes out 16 = s2.readBytes (scratch + 88) 16 := by
      rw [show (16 : Nat) = 8 + 8 from rfl, readBytes_add, readBytes_add, hfirst,
        show ((8 : Nat).toUInt64) = (8 : UInt64) from rfl, hsecond, UInt64.add_assoc]
      rfl
    rw [hsplit, readBytes_take s2 (scratch + 88) (show 16 ≤ 32 by decide)]
    have hall : s2.readBytes (scratch + 88) 32 = digest := by
      have := SvmState.readBytes_writeBytes_same s1 (scratch + 88) digest (by omega)
      rwa [hdlen] at this
    rw [hall]
    show (Sha256.hash (s1.readSliceVec (scratch + 264) 2)).take 16 = _
    rw [hmsg]; rfl
  · -- the prefix and slice descriptor 0 are untouched
    have keep : ∀ y : UInt64, y.toNat < scratch.toNat + 86 ∨
        (scratch.toNat + 264 ≤ y.toNat ∧ y.toNat < scratch.toNat + 280) → s3.mem y = s.mem y := by
      intro y hy
      rw [f3 y (by omega), f2 y (by omega), f1 y (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · exact (readBytes_congr (by omega) (fun y h1 h2 => keep y (by omega))).trans hpre
    · exact (readU64_congr (by omega) (fun y h1 h2 => keep y (by omega))).trans hd0
    · exact (readU64_congr (by omega) (fun y h1 h2 => keep y (by omega))).trans hl0
  · intro y hy88 hy280 hyout
    rw [f3 y hyout, f2 y hy88, f1 y hy280]


/-! ### `copy16` -/

/-- `copy16 dst src` between disjoint ranges: `dst` reads as `src` did, nothing else changes. -/
theorem copy16_spec (s : SvmState) (dst src : UInt64) (hd : dst.toNat + 16 ≤ 2 ^ 64)
    (hs : src.toNat + 16 ≤ 2 ^ 64)
    (hdisj : dst.toNat + 16 ≤ src.toNat ∨ src.toNat + 16 ≤ dst.toNat) :
    ∃ s', copy16 dst src s = .ok () s' ∧ s'.readBytes dst 16 = s.readBytes src 16 ∧
      ∀ y : UInt64, (y.toNat < dst.toNat ∨ dst.toNat + 16 ≤ y.toNat) → s'.mem y = s.mem y := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hd8 : (dst + 8).toNat = dst.toNat + 8 := toNat_add_of_lt (by rw [h8]; omega)
  have hs8 : (src + 8).toNat = src.toNat + 8 := toNat_add_of_lt (by rw [h8]; omega)
  let s1 := s.writeU64 dst (s.readU64 src)
  let s2 := s1.writeU64 (dst + 8) (s1.readU64 (src + 8))
  refine ⟨s2, copy16_run s dst src, ?_, ?_⟩
  · have hfirst : s2.readBytes dst 8 = s.readBytes src 8 := by
      show (s1.writeU64 (dst + 8) _).readBytes dst 8 = _
      rw [readBytes_congr (s2 := s1) (by omega)
        (fun y h1 h2 => mem_writeU64_outside (by omega) (by omega))]
      exact readBytes_writeU64_readU64 _ _ _
    have hsecond : s2.readBytes (dst + 8) 8 = s.readBytes (src + 8) 8 := by
      show (s1.writeU64 (dst + 8) _).readBytes (dst + 8) 8 = _
      rw [readBytes_writeU64_readU64]
      exact readBytes_congr (by omega) (fun y h1 h2 => mem_writeU64_outside (by omega) (by omega))
    rw [show (16 : Nat) = 8 + 8 from rfl, readBytes_add, readBytes_add,
      show ((8 : Nat).toUInt64) = (8 : UInt64) from rfl, hfirst, hsecond]
  · intro y hy
    show (s1.writeU64 (dst + 8) _).mem y = _
    rw [mem_writeU64_outside (by omega) (by omega), mem_writeU64_outside (by omega) (by omega)]

/-! ### `tweak2` -/

/-- `H`: from a state where the prefix holds, `tweak2 scratch out left right` writes
`thash` of the 16 bytes at `left`, then the 16 at `right`, to the 16 bytes at `out`. It keeps
the prefix and changes only slice descriptors 1 and 2, the hash output and `out`. `out` may be
`left` or `right`, as in a Merkle climb. -/
theorem tweak2_spec (s : SvmState) (scratch out left right : UInt64) (seed : Bytes)
    (adrs : Adrs) (hP : PrefixHolds s scratch seed adrs)
    (hS : scratch.toNat + 920 < 2 ^ 64) (hal : scratch.toNat % 8 = 0)
    (hl : left.toNat + 16 ≤ 2 ^ 64)
    (hlD : left.toNat + 16 ≤ scratch.toNat + 280 ∨ scratch.toNat + 312 ≤ left.toNat)
    (hr : right.toNat + 16 ≤ 2 ^ 64)
    (hrD : right.toNat + 16 ≤ scratch.toNat + 280 ∨ scratch.toNat + 312 ≤ right.toNat)
    (ho : out.toNat + 16 ≤ 2 ^ 64)
    (hoS : scratch.toNat + 120 ≤ out.toNat)
    (hoD : out.toNat + 16 ≤ scratch.toNat + 264 ∨ scratch.toNat + 312 ≤ out.toNat) :
    ∃ s', tweak2 scratch out left right s = .ok () s' ∧
      s'.readBytes out 16 =
        thash SHA2_128s seed adrs (s.readBytes left 16 ++ s.readBytes right 16) ∧
      PrefixHolds s' scratch seed adrs ∧
      ∀ y : UInt64, (y.toNat < scratch.toNat + 88 ∨ scratch.toNat + 120 ≤ y.toNat) →
        (y.toNat < scratch.toNat + 280 ∨ scratch.toNat + 312 ≤ y.toNat) →
        (y.toNat < out.toNat ∨ out.toNat + 16 ≤ y.toNat) → s'.mem y = s.mem y := by
  obtain ⟨hpre, hd0, hl0⟩ := hP
  have hA : ∀ c : UInt64, c.toNat ≤ 920 → (scratch + c).toNat = scratch.toNat + c.toNat :=
    fun c hc => toNat_add_of_lt (by omega)
  have e280 : scratch + Scratch.slices + 1 * 16 = scratch + 280 := by
    show scratch + 264 + 1 * 16 = scratch + 280; rw [UInt64.add_assoc]; rfl
  have e288 : scratch + Scratch.slices + (1 * 16 + 8) = scratch + 288 := by
    show scratch + 264 + (1 * 16 + 8) = scratch + 288; rw [UInt64.add_assoc]; rfl
  have e296 : scratch + Scratch.slices + 2 * 16 = scratch + 296 := by
    show scratch + 264 + 2 * 16 = scratch + 296; rw [UInt64.add_assoc]; rfl
  have e304 : scratch + Scratch.slices + (2 * 16 + 8) = scratch + 304 := by
    show scratch + 264 + (2 * 16 + 8) = scratch + 304; rw [UInt64.add_assoc]; rfl
  have hres : scratch + Scratch.hash ≠ 0 := by
    intro h; have := congrArg UInt64.toNat h; rw [hA 88 (by decide)] at this; simp at this
  have hvals : scratch + Scratch.slices ≠ 0 := by
    intro h; have := congrArg UInt64.toNat h; rw [hA 264 (by decide)] at this; simp at this
  have n88 : (scratch + 88).toNat = scratch.toNat + 88 := hA 88 (by decide)
  have n264 : (scratch + 264).toNat = scratch.toNat + 264 := hA 264 (by decide)
  have n272 : (scratch + 272).toNat = scratch.toNat + 272 := hA 272 (by decide)
  have n280 : (scratch + 280).toNat = scratch.toNat + 280 := hA 280 (by decide)
  have n288 : (scratch + 288).toNat = scratch.toNat + 288 := hA 288 (by decide)
  have n296 : (scratch + 296).toNat = scratch.toNat + 296 := hA 296 (by decide)
  have n304 : (scratch + 304).toNat = scratch.toNat + 304 := hA 304 (by decide)
  let s1 := (((s.writeU64 (scratch + 280) left).writeU64 (scratch + 288) 16).writeU64
    (scratch + 296) right).writeU64 (scratch + 304) 16
  let digest := Sha256.hash (s1.readSliceVec (scratch + 264) 3)
  let s2 := s1.writeBytes (scratch + 88) digest
  have hdlen : digest.length = 32 := Sha256.hash_length _
  obtain ⟨s3, hc3, hr3, hf3⟩ := copy16_spec s2 out (scratch + 88) ho (by omega) (by omega)
  have hrun : tweak2 scratch out left right s = .ok () s3 := by
    simp only [tweak2, Bind.bind, SolanaM.bind, setSlice_run, e280, e288, e296, e304,
      hashSlices_run _ scratch 3 hres hvals hal (by decide)]
    exact hc3
  have f1 : ∀ y : UInt64, (y.toNat < scratch.toNat + 280 ∨ scratch.toNat + 312 ≤ y.toNat) →
      s1.mem y = s.mem y := by
    intro y hy
    show ((((s.writeU64 (scratch + 280) left).writeU64 (scratch + 288) 16).writeU64
      (scratch + 296) right).writeU64 (scratch + 304) 16).mem y = _
    rw [mem_writeU64_outside (by omega) (by omega), mem_writeU64_outside (by omega) (by omega),
      mem_writeU64_outside (by omega) (by omega), mem_writeU64_outside (by omega) (by omega)]
  have f2 : ∀ y : UInt64, (y.toNat < scratch.toNat + 88 ∨ scratch.toNat + 120 ≤ y.toNat) →
      s2.mem y = s1.mem y := fun y hy => mem_writeBytes_outside (by omega) (by omega)
  -- the descriptors the hash reads
  have rd : ∀ (c : UInt64) (v : UInt64) (t : SvmState), c.toNat ≤ 912 →
      (t.writeU64 (scratch + c) v).readU64 (scratch + c) = v := fun _ _ _ _ =>
    readU64_writeU64_same' _ _ _
  have hd0' : s1.readU64 (scratch + 264) = scratch :=
    (readU64_congr (by omega) (fun y h1 h2 => f1 y (by omega))).trans hd0
  have hl0' : s1.readU64 (scratch + 272) = 86 :=
    (readU64_congr (by omega) (fun y h1 h2 => f1 y (by omega))).trans hl0
  have hd1 : s1.readU64 (scratch + 280) = left := by
    show ((((s.writeU64 (scratch + 280) left).writeU64 (scratch + 288) 16).writeU64
      (scratch + 296) right).writeU64 (scratch + 304) 16).readU64 _ = _
    rw [readU64_congr (s2 := s.writeU64 (scratch + 280) left) (by omega) (fun y h1 h2 => by
      rw [mem_writeU64_outside (by omega) (by omega), mem_writeU64_outside (by omega) (by omega),
        mem_writeU64_outside (by omega) (by omega)])]
    exact readU64_writeU64_same' _ _ _
  have hl1 : s1.readU64 (scratch + 288) = 16 := by
    show ((((s.writeU64 (scratch + 280) left).writeU64 (scratch + 288) 16).writeU64
      (scratch + 296) right).writeU64 (scratch + 304) 16).readU64 _ = _
    rw [readU64_congr (s2 := (s.writeU64 (scratch + 280) left).writeU64 (scratch + 288) 16)
      (by omega) (fun y h1 h2 => by
      rw [mem_writeU64_outside (by omega) (by omega), mem_writeU64_outside (by omega) (by omega)])]
    exact readU64_writeU64_same' _ _ _
  have hd2 : s1.readU64 (scratch + 296) = right := by
    show ((((s.writeU64 (scratch + 280) left).writeU64 (scratch + 288) 16).writeU64
      (scratch + 296) right).writeU64 (scratch + 304) 16).readU64 _ = _
    rw [readU64_congr (s2 := ((s.writeU64 (scratch + 280) left).writeU64 (scratch + 288) 16).writeU64
      (scratch + 296) right) (by omega) (fun y h1 h2 => by
      rw [mem_writeU64_outside (by omega) (by omega)])]
    exact readU64_writeU64_same' _ _ _
  have hl2 : s1.readU64 (scratch + 304) = 16 := readU64_writeU64_same' _ _ _
  have hpre1 : s1.readBytes scratch 86 = s.readBytes scratch 86 :=
    readBytes_congr (by omega) (fun y h1 h2 => f1 y (by omega))
  have hleft1 : s1.readBytes left 16 = s.readBytes left 16 :=
    readBytes_congr hl (fun y h1 h2 => f1 y (by omega))
  have hright1 : s1.readBytes right 16 = s.readBytes right 16 :=
    readBytes_congr hr (fun y h1 h2 => f1 y (by omega))
  have hmsg : s1.readSliceVec (scratch + 264) 3 =
      seed ++ toByte 0 48 ++ adrs.compress ++ (s.readBytes left 16 ++ s.readBytes right 16) := by
    have e272 : scratch + 264 + 8 = scratch + 272 := by rw [UInt64.add_assoc]; rfl
    have e280' : scratch + 264 + 16 = scratch + 280 := by rw [UInt64.add_assoc]; rfl
    have e288' : scratch + 280 + 8 = scratch + 288 := by rw [UInt64.add_assoc]; rfl
    have e296' : scratch + 280 + 16 = scratch + 296 := by rw [UInt64.add_assoc]; rfl
    have e304' : scratch + 296 + 8 = scratch + 304 := by rw [UInt64.add_assoc]; rfl
    simp only [SvmState.readSliceVec, e272, e280', e288', e296', e304', hd0', hl0', hd1, hl1,
      hd2, hl2, List.append_nil]
    rw [show (86 : UInt64).toNat = 86 from rfl, show (16 : UInt64).toNat = 16 from rfl, hpre1, hpre,
      hleft1, hright1, List.append_assoc]
  refine ⟨s3, hrun, ?_, ?_, ?_⟩
  · rw [hr3, readBytes_take s2 (scratch + 88) (show 16 ≤ 32 by decide)]
    have hall : s2.readBytes (scratch + 88) 32 = digest := by
      have := SvmState.readBytes_writeBytes_same s1 (scratch + 88) digest (by omega)
      rwa [hdlen] at this
    rw [hall]
    show (Sha256.hash (s1.readSliceVec (scratch + 264) 3)).take 16 = _
    rw [hmsg]; rfl
  · have keep : ∀ y : UInt64, y.toNat < scratch.toNat + 86 ∨
        (scratch.toNat + 264 ≤ y.toNat ∧ y.toNat < scratch.toNat + 280) → s3.mem y = s.mem y := by
      intro y hy
      rw [hf3 y (by omega), f2 y (by omega), f1 y (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · exact (readBytes_congr (by omega) (fun y h1 h2 => keep y (by omega))).trans hpre
    · exact (readU64_congr (by omega) (fun y h1 h2 => keep y (by omega))).trans hd0
    · exact (readU64_congr (by omega) (fun y h1 h2 => keep y (by omega))).trans hl0
  · intro y hy88 hy280 hyout
    rw [hf3 y hyout, f2 y hy88, f1 y hy280]

/-- info: 'SlhDsaProof.tweak1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tweak1_spec

/-- info: 'SlhDsaProof.tweak2_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tweak2_spec

end SlhDsaProof
