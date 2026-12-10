import LeanSVM.Verify.Memory

/-!
# Memory lemmas

Byte-level facts about lean-svm's memory model that the verifier's proofs use: how `readBytes`
splits, what a word copy leaves behind, and which bytes a write leaves alone.
-/

open LeanSVM LeanSVM.Verify

namespace SlhDsaProof

/-- The `else` branch of a dependent `if` whose condition is false. -/
theorem dite_neg' {c : Prop} [Decidable c] {α : Sort _} {t : c → α} {e : ¬ c → α} (h : ¬ c) :
    dite c t e = e h := by simp [h]

/-- The `then` branch of a dependent `if` whose condition is true. -/
theorem dite_pos' {c : Prop} [Decidable c] {α : Sort _} {t : c → α} {e : ¬ c → α} (h : c) :
    dite c t e = t h := by simp [h]

/-- The `else` branch of an `if` whose condition is false. -/
theorem ite_neg' {c : Prop} [Decidable c] {α : Sort _} {t e : α} (h : ¬ c) : ite c t e = e := by
  simp [h]

/-- The `then` branch of an `if` whose condition is true. -/
theorem ite_pos' {c : Prop} [Decidable c] {α : Sort _} {t e : α} (h : c) : ite c t e = t := by
  simp [h]

theorem u64_self_eq_add (a k : UInt64) : (a = a + k) = (k = 0) := by
  apply propext; constructor
  · intro h
    have h1 := congrArg UInt64.toNat h
    rw [UInt64.toNat_add] at h1
    have := a.toNat_lt; have := k.toNat_lt
    apply UInt64.toNat_inj.mp; simp; omega
  · intro h; subst h; simp

theorem u64_add_eq_self (a k : UInt64) : (a + k = a) = (k = 0) := by
  rw [← u64_self_eq_add a k]; exact propext eq_comm

/-- `a + k` as a number, when it does not wrap. -/
theorem toNat_add_of_lt {a k : UInt64} (h : a.toNat + k.toNat < 2 ^ 64) :
    (a + k).toNat = a.toNat + k.toNat :=
  u64_add_toNat_noWrap h

/-- Writing back the 8 bytes read at `src` makes `dst` read as `src` did. -/
theorem readBytes_writeU64_readU64 (s : SvmState) (dst src : UInt64) :
    (s.writeU64 dst (s.readU64 src)).readBytes dst 8 = s.readBytes src 8 := by
  simp only [SvmState.readBytes, SvmState.readU8, SvmState.writeU64, SvmState.writeU32,
    SvmState.writeU16, SvmState.writeU8, SvmState.readU64, SvmState.readU32,
    UInt64.add_assoc, UInt64.reduceAdd]
  simp (config := { decide := true }) only [beq_iff_eq, UInt64.add_right_inj, reduceIte,
    u64_self_eq_add, u64_add_eq_self]
  generalize s.mem src = b0
  generalize s.mem (src + 1) = b1
  generalize s.mem (src + 2) = b2
  generalize s.mem (src + 3) = b3
  generalize s.mem (src + 4) = b4
  generalize s.mem (src + 5) = b5
  generalize s.mem (src + 6) = b6
  generalize s.mem (src + 7) = b7
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
      UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      UInt64.toBitVec_shiftRight, UInt64.toBitVec_toUInt32,
      UInt32.toBitVec_toUInt16, UInt16.toBitVec_toUInt8, UInt32.toBitVec_shiftRight,
      UInt16.toBitVec_shiftRight, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
    -- eight bit positions, each a closed computation
    obtain _ | _ | _ | _ | _ | _ | _ | _ | i := i
    all_goals first
      | omega
      | simp (disch := decide)

/-- `readBytes` over `m + n` bytes is the first `m`, then the next `n`. -/
theorem readBytes_add (s : SvmState) (a : UInt64) (m n : Nat) :
    s.readBytes a (m + n) = s.readBytes a m ++ s.readBytes (a + m.toUInt64) n := by
  induction m generalizing a with
  | zero => simp [SvmState.readBytes]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [SvmState.readBytes, List.cons_append, ih (a + 1)]
    congr 2
    rw [UInt64.add_assoc]; congr 1
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add, Nat.toUInt64]
    omega

/-- The first `m` of `n` bytes. -/
theorem readBytes_take (s : SvmState) (a : UInt64) {m n : Nat} (h : m ≤ n) :
    s.readBytes a m = (s.readBytes a n).take m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [readBytes_add]
  have : (s.readBytes a m).length = m := by
    clear h; induction m generalizing a <;> simp [SvmState.readBytes, *]
  simp [this]

/-- `readBytes` sees only the bytes it reads. -/
theorem readBytes_congr {s1 s2 : SvmState} {a : UInt64} {n : Nat} (hnw : a.toNat + n ≤ 2 ^ 64)
    (h : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → s1.mem x = s2.mem x) :
    s1.readBytes a n = s2.readBytes a n :=
  SvmState.readBytes_eq_of_mem_eq s1 s2 a n hnw h

/-- `readU64` sees only the 8 bytes it reads. -/
theorem readU64_congr {s1 s2 : SvmState} {a : UInt64} (hnw : a.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 → s1.mem x = s2.mem x) :
    s1.readU64 a = s2.readU64 a :=
  readU64_eq_of_memEqRange hnw (fun x hx => by
    unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
    exact h x hx.1 (by omega))

/-- A word write changes only its 8 bytes. -/
theorem mem_writeU64_outside {s : SvmState} {a v x : UInt64} (hnw : a.toNat + 8 ≤ 2 ^ 64)
    (h : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) : (s.writeU64 a v).mem x = s.mem x :=
  mem_writeU64_outside_span s a x v hnw (by
    intro hx; unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)

/-- A byte-string write changes only its bytes. -/
theorem mem_writeBytes_outside {s : SvmState} {a x : UInt64} {bs : List UInt8}
    (hnw : a.toNat + bs.length ≤ 2 ^ 64) (h : x.toNat < a.toNat ∨ a.toNat + bs.length ≤ x.toNat) :
    (s.writeBytes a bs).mem x = s.mem x :=
  SvmState.writeBytes_mem_outside s a bs x hnw h

end SlhDsaProof
