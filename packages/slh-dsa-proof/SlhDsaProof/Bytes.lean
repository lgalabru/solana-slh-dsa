import SlhDsa.Spec

/-!
# Big-endian arithmetic

The specification reads digits and indices off `toInt X` in closed form (`SlhDsa.base2b`); the
program reads one or two bytes and shifts. `toInt_window` connects them: dividing `toInt X` to
drop the bytes after a window, and reducing modulo the window's range, gives `toInt` of the
window.
-/

open SlhDsa

namespace SlhDsaProof

theorem toInt_foldl (X : Bytes) (acc : Nat) :
    X.foldl (fun total byte => 256 * total + byte.toNat) acc = acc * 256 ^ X.length + toInt X := by
  induction X generalizing acc with
  | nil => simp [toInt]
  | cons x xs ih =>
    simp only [List.foldl_cons, toInt, List.length_cons]
    rw [ih, ih (256 * 0 + x.toNat), Nat.pow_succ]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_mul]
    rw [Nat.mul_comm (256 ^ xs.length) 256, ← Nat.mul_assoc, Nat.mul_comm acc 256, Nat.add_assoc]

theorem toInt_append (A B : Bytes) : toInt (A ++ B) = toInt A * 256 ^ B.length + toInt B := by
  unfold toInt; rw [List.foldl_append, toInt_foldl]; rfl

theorem toInt_cons (x : UInt8) (xs : Bytes) :
    toInt (x :: xs) = x.toNat * 256 ^ xs.length + toInt xs := by
  rw [show x :: xs = [x] ++ xs from rfl, toInt_append]; simp [toInt]

theorem toInt_nil : toInt [] = 0 := rfl

theorem toInt_lt (X : Bytes) : toInt X < 256 ^ X.length := by
  induction X with
  | nil => simp [toInt]
  | cons x xs ih =>
    rw [toInt_cons, List.length_cons, Nat.pow_succ]
    have hx : x.toNat ≤ 255 := by have := x.toNat_lt; omega
    have := Nat.mul_le_mul_right (256 ^ xs.length) hx
    omega

theorem window_arith (a b c P Q : Nat) (hP : 0 < P) (hb : b < Q) (hc : c < P) :
    (a * (Q * P) + (b * P + c)) / P % Q = b := by
  have e : a * (Q * P) + (b * P + c) = c + (a * Q + b) * P := by
    rw [Nat.add_mul, ← Nat.mul_assoc]; omega
  rw [e, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hc, Nat.zero_add, Nat.mul_comm a Q,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-- The window of `len` bytes starting at byte `k`: drop the bytes after it, keep its range. -/
theorem toInt_window (X : Bytes) (k len : Nat) (h : k + len ≤ X.length) :
    toInt X / 256 ^ (X.length - (k + len)) % 256 ^ len = toInt ((X.drop k).take len) := by
  have hX : X = X.take k ++ ((X.drop k).take len ++ (X.drop k).drop len) := by
    conv => lhs; rw [← List.take_append_drop k X, ← List.take_append_drop len (X.drop k)]
  have hCl : ((X.drop k).drop len).length = X.length - (k + len) := by simp
  have hBl : ((X.drop k).take len).length = len := by simp; omega
  have hT : toInt X = toInt (X.take k ++ ((X.drop k).take len ++ (X.drop k).drop len)) :=
    congrArg toInt hX
  rw [← hCl, hT, toInt_append, toInt_append, List.length_append, hBl, Nat.pow_add]
  exact window_arith _ _ _ _ _ (Nat.pow_pos (by decide))
    (by have := toInt_lt ((X.drop k).take len); rwa [hBl] at this) (toInt_lt _)

/-- The single byte at `k`. -/
theorem toInt_byte (X : Bytes) (k : Nat) (h : k < X.length) :
    toInt X / 256 ^ (X.length - (k + 1)) % 256 = X[k].toNat := by
  have := toInt_window X k 1 (by omega)
  rw [Nat.pow_one] at this
  rw [this]
  have hd : (X.drop k).take 1 = [X[k]] := by
    rw [List.take_one, List.head?_drop]; simp [h]
  rw [hd, toInt_cons, toInt_nil]; simp

/-! ### WOTS+ message digits: nibbles -/

/-- The nibbles of a byte string, most significant first, one per byte: what `messageDigits`
writes. -/
def nib : Bytes → Bytes
  | [] => []
  | x :: xs => (x >>> 4) :: (x &&& 15) :: nib xs

theorem nib_length (X : Bytes) : (nib X).length = 2 * X.length := by
  induction X with
  | nil => rfl
  | cons x xs ih => simp [nib, ih]; omega

theorem nib_getElem (X : Bytes) (i : Nat) (h : i < (nib X).length) :
    (nib X)[i] = if i % 2 = 0 then X[i / 2]'(by rw [nib_length] at h; omega) >>> 4
      else X[i / 2]'(by rw [nib_length] at h; omega) &&& 15 := by
  induction X generalizing i with
  | nil => simp [nib] at h
  | cons x xs ih =>
    match i with
    | 0 => simp [nib]
    | 1 => simp [nib]
    | i + 2 =>
      simp only [nib, List.getElem_cons_succ]
      rw [ih i (by simp [nib, nib_length] at h ⊢; omega)]
      have e1 : (i + 2) % 2 = i % 2 := by omega
      have e2 : (i + 2) / 2 = i / 2 + 1 := by omega
      simp only [e1, e2, List.getElem_cons_succ]

theorem u8_shr4 (x : UInt8) : (x >>> 4).toNat = x.toNat / 16 := by
  simp [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

theorem u8_and15 (x : UInt8) : (x &&& 15).toNat = x.toNat % 16 := by
  rw [UInt8.toNat_and, show (15 : UInt8).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- `base_2b(X, 4, 2|X|)` is the nibbles of `X`. -/
theorem base2b_nib (X : Bytes) : base2b X 4 (2 * X.length) = (nib X).map UInt8.toNat := by
  apply List.ext_getElem (by simp [base2b, nib_length])
  intro i h1 h2
  simp only [base2b, List.getElem_map, List.getElem_range, nib_getElem]
  simp only [List.length_map, List.length_range, base2b] at h1
  have hk : i / 2 < X.length := by omega
  have hT := toInt_byte X (i / 2) hk
  generalize hT' : toInt X / 256 ^ (X.length - (i / 2 + 1)) = T at hT
  have hpow : 2 ^ (8 * X.length - 4 * (i + 1)) =
      256 ^ (X.length - (i / 2 + 1)) * 2 ^ (4 * (1 - i % 2)) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
  rw [hpow, ← Nat.div_div_eq_div_mul, hT']
  split
  · rename_i hr
    rw [hr, u8_shr4, ← hT, show 4 * (1 - 0) = 4 from rfl, show (2 : Nat) ^ 4 = 16 from rfl,
      show (256 : Nat) = 16 * 16 from rfl, Nat.mod_mul_right_div_self]
  · rename_i hr
    rw [show i % 2 = 1 by omega, u8_and15, ← hT, show 4 * (1 - 1) = 0 from rfl, Nat.pow_zero,
      Nat.div_one, show (2 : Nat) ^ 4 = 16 from rfl, Nat.mod_mod_of_dvd _ (by decide)]

/-! ### `toByte` -/

theorem toByte_succ (x n : Nat) : toByte x (n + 1) = (x / 256 ^ n).toUInt8 :: toByte x n := by
  simp [toByte, List.range_succ]

theorem toInt_toByte (x n : Nat) : toInt (toByte x n) = x % 256 ^ n := by
  induction n with
  | zero => simp [toByte, toInt, Nat.mod_one]
  | succ n ih =>
    rw [toByte_succ, toInt_cons, ih, show (toByte x n).length = n by simp [toByte]]
    rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_comm, Nat.add_comm]
    simp [Nat.toUInt8]

/-! ### WOTS+ checksum digits -/

/-- Algorithm 8, lines 5 to 7, for SHA2-128s: `csum` shifted left by 4, on two bytes, read as
three base-16 digits, is the three nibbles of `csum`. -/
theorem base2b_checksum (v : Nat) (hv : v < 4096) :
    base2b (toByte (v * 2 ^ 4) 2) 4 3 = [v / 256 % 16, v / 16 % 16, v % 16] := by
  have h : toInt (toByte (v * 2 ^ 4) 2) = v * 16 := by
    rw [toInt_toByte]; exact Nat.mod_eq_of_lt (by omega)
  simp only [base2b, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, h, show (toByte (v * 2 ^ 4) 2).length = 2 by simp [toByte]]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩⟩
  · rw [show 8 * 2 - 4 * (0 + 1) = 12 from rfl, show (2 : Nat) ^ 12 = 16 * 256 from rfl,
      Nat.mul_comm v 16, Nat.mul_div_mul_left _ _ (by decide)]
  · rw [show 8 * 2 - 4 * (1 + 1) = 8 from rfl, show (2 : Nat) ^ 8 = 16 * 16 from rfl,
      Nat.mul_comm v 16, Nat.mul_div_mul_left _ _ (by decide)]
  · rw [show 8 * 2 - 4 * (2 + 1) = 4 from rfl, show (2 : Nat) ^ 4 = 16 from rfl,
      Nat.mul_div_cancel _ (by decide)]

/-! ### FORS indices: 12-bit windows -/

/-- Index `i` of `base_2b(md, 12, 14)` (Algorithm 17, line 1, for SHA2-128s), read as the program
does: the two bytes holding bits `12i … 12i + 11`, shifted down by what is left of the 16. -/
theorem base2b_fors (md : Bytes) (hmd : md.length = 21) (i : Nat) (hi : i < 14) :
    (base2b md 12 14)[i]'(by simp [base2b]; omega) =
      toInt ((md.drop (12 * i / 8)).take 2) / 2 ^ (4 - 12 * i % 8) % 4096 := by
  simp only [base2b, List.getElem_map, List.getElem_range, hmd]
  have hq : 12 * i / 8 + 2 ≤ 21 := by omega
  have hW := toInt_window md (12 * i / 8) 2 (by omega)
  rw [hmd] at hW
  generalize hT : toInt md / 256 ^ (21 - (12 * i / 8 + 2)) = T at hW
  have hpow : 2 ^ (8 * 21 - 12 * (i + 1)) = 256 ^ (21 - (12 * i / 8 + 2)) * 2 ^ (4 - 12 * i % 8) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
  rw [hpow, ← Nat.div_div_eq_div_mul, hT, ← hW]
  have hr : 12 * i % 8 = 0 ∨ 12 * i % 8 = 4 := by omega
  rcases hr with hr | hr <;> rw [hr]
  · -- an even index: the field is the top 12 bits of the two bytes
    rw [show 4 - 0 = 4 from rfl, show (2 : Nat) ^ 4 = 16 from rfl, show (256 : Nat) ^ 2 = 16 * 4096 from rfl,
      Nat.mod_mul_right_div_self, Nat.mod_mod]
  · -- an odd index: the bottom 12 bits
    rw [show 4 - 4 = 0 from rfl, Nat.pow_zero, Nat.div_one, Nat.div_one,
      show (256 : Nat) ^ 2 = 4096 * 16 from rfl, Nat.mod_mul_right_mod]

/-! ### WOTS+ digits for SHA2-128s -/

theorem nib_le (X : Bytes) : ∀ d ∈ nib X, d.toNat ≤ 15 := by
  induction X with
  | nil => simp [nib]
  | cons x xs ih =>
    intro d hd
    simp only [nib, List.mem_cons] at hd
    rcases hd with rfl | rfl | hd
    · rw [u8_shr4]; have := x.toNat_lt; omega
    · rw [u8_and15]; omega
    · exact ih d hd

theorem sum_le (l : List UInt8) (h : ∀ d ∈ l, d.toNat ≤ 15) :
    (l.map fun d => 15 - d.toNat).sum ≤ 15 * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := ih (fun d hd => h d (List.mem_cons_of_mem _ hd)); omega

/-- `wotsDigits` for SHA2-128s: the nibbles of the message, then the checksum's three. -/
theorem wotsDigits_eq (M : Bytes) (hM : M.length = 16) :
    wotsDigits SHA2_128s M = (nib M).map UInt8.toNat ++
      [((nib M).map fun d => 15 - d.toNat).sum / 256 % 16,
       ((nib M).map fun d => 15 - d.toNat).sum / 16 % 16,
       ((nib M).map fun d => 15 - d.toNat).sum % 16] := by
  have hmsg : base2b M SHA2_128s.lgw SHA2_128s.len1 = (nib M).map UInt8.toNat := by
    rw [show SHA2_128s.lgw = 4 from rfl, show SHA2_128s.len1 = 2 * M.length by rw [hM]; rfl]
    exact base2b_nib M
  have hbound : ((nib M).map fun d => 15 - d.toNat).sum < 4096 := by
    have := sum_le (nib M) (nib_le M); rw [nib_length, hM] at this; omega
  simp only [wotsDigits, hmsg, List.map_map]
  rw [show SHA2_128s.w - 1 = 15 from rfl, show (8 - SHA2_128s.len2 * SHA2_128s.lgw % 8) % 8 = 4 from rfl,
    show (SHA2_128s.len2 * SHA2_128s.lgw + 7) / 8 = 2 from rfl, show SHA2_128s.lgw = 4 from rfl,
    show SHA2_128s.len2 = 3 from rfl]
  rw [show (fun d => 15 - d) ∘ UInt8.toNat = fun d : UInt8 => 15 - d.toNat from rfl,
    base2b_checksum _ hbound]

end SlhDsaProof
