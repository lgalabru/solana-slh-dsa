import SlhDsaProof.Store

/-!
# Lists of bytes in memory

The specification cuts byte strings with `chunks`, indexes them with `zipIdx` and `getD`; the
program reads at computed offsets. These lemmas say the two agree: `chunks` of a read is the
reads at each offset, and element `k` of a read is the byte at `a + k`.
-/

open LeanSVM SlhDsa

namespace SlhDsaProof

theorem toUInt64_add (a b : Nat) : (a + b).toUInt64 = a.toUInt64 + b.toUInt64 := by
  apply UInt64.toNat_inj.mp; simp [Nat.toUInt64, UInt64.toNat_add]

theorem readBytes_getElem (s : SvmState) (a : UInt64) (n k : Nat) (h : k < (s.readBytes a n).length) :
    (s.readBytes a n)[k] = s.readU8 (a + k.toUInt64) := by
  induction n generalizing a k with
  | zero => simp [SvmState.readBytes] at h
  | succ n ih =>
    cases k with
    | zero => simp [SvmState.readBytes, Nat.toUInt64]
    | succ k =>
      simp only [SvmState.readBytes, List.getElem_cons_succ]
      rw [ih (a + 1) k (by simp [readBytes_length] at h ⊢; omega), UInt64.add_assoc,
        toUInt64_add k 1, UInt64.add_comm k.toUInt64]
      rfl

theorem chunksAux_readBytes (s : SvmState) (size : Nat) (hsize : 0 < size) :
    ∀ (k fuel : Nat) (a : UInt64), k ≤ fuel →
    chunksAux size fuel (s.readBytes a (size * k)) =
      (List.range k).map fun j => s.readBytes (a + (size * j).toUInt64) size
  | 0, fuel, a, _ => by cases fuel <;> simp [chunksAux, SvmState.readBytes]
  | k + 1, fuel + 1, a, hk => by
    have hne : s.readBytes a (size * (k + 1)) ≠ [] := by
      intro h
      have hp : 0 < size * (k + 1) := Nat.mul_pos hsize (Nat.succ_pos k)
      have := congrArg List.length h; rw [readBytes_length, List.length_nil] at this; omega
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    rw [hx]; simp only [chunksAux]; rw [← hx]
    rw [← readBytes_take s a (show size ≤ size * (k + 1) by
        rw [Nat.mul_succ]; omega),
      readBytes_drop s a (show size ≤ size * (k + 1) by rw [Nat.mul_succ]; omega),
      show size * (k + 1) - size = size * k by rw [Nat.mul_succ]; omega,
      chunksAux_readBytes s size hsize k fuel (a + size.toUInt64) (by omega),
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.mul_zero, Nat.toUInt64, List.cons.injEq]
    refine ⟨by rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero], ?_⟩
    apply List.map_congr_left; intro j _
    simp only [Function.comp, UInt64.add_assoc]; congr 2
    apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add]; rw [Nat.mul_succ]; omega

theorem chunks_readBytes (s : SvmState) (a : UInt64) (size k : Nat) (hsize : 0 < size) :
    chunks (s.readBytes a (size * k)) size =
      (List.range k).map fun j => s.readBytes (a + (size * j).toUInt64) size := by
  unfold chunks
  simp only [Nat.pos_iff_ne_zero.mp hsize, ↓reduceIte, readBytes_length]
  exact chunksAux_readBytes s size hsize k _ a (by
    cases k with
    | zero => omega
    | succ k => rw [Nat.mul_succ]; have : 1 ≤ size := hsize; have := Nat.le_mul_of_pos_left (k + 1) hsize; omega)

theorem zipIdx_map_range {α : Type} (g : Nat → α) (k : Nat) :
    ((List.range k).map g).zipIdx = (List.range k).map fun j => (g j, j) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2; simp

end SlhDsaProof
