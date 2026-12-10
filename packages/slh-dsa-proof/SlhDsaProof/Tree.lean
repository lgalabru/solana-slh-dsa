import SlhDsaProof.Wots

/-!
# Layer 4: Merkle trees

The Merkle climb shared by XMSS and FORS, Algorithm 11 (`xmss_pkFromSig`), the hypertree of
Algorithm 13, and FORS (Algorithm 17), each against `SlhDsa.Spec`.
-/

open LeanSVM LeanSVM.Verify SlhDsa SlhDsaProgram

namespace SlhDsaProof

/-! ### The climb -/

/-- Bit `j` of `x`, as the program tests it. -/
theorem u64_bit (x j : UInt64) (hj : j.toNat < 64) :
    ((x >>> j) &&& 1 == 0) = decide (x.toNat / 2 ^ j.toNat % 2 = 0) := by
  have h : ((x >>> j) &&& 1).toNat = x.toNat / 2 ^ j.toNat % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hj,
      show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← h]
  exact ⟨fun e => by rw [e]; rfl, fun e => UInt64.toNat_inj.mp e⟩

theorem u64_shr (x j : UInt64) (hj : j.toNat < 64) : (x >>> j).toNat = x.toNat / 2 ^ j.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hj, Nat.shiftRight_eq_div_pow]

/-- Offsets `climb` may change: the tree height and index, the hash steps, `cur`. -/
def ClimbScratch (k : Nat) : Prop :=
  (78 ≤ k ∧ k < 86) ∨ HashScratch k ∨ (120 ≤ k ∧ k < 136)

/-- The Merkle climb of Algorithms 11 and 17, from height `j`: `cur` climbs the remaining
`height − j` levels with the siblings at `auth`, as `SlhDsa.climbStep` does from the address whose
tree index is `start / 2^j`. -/
theorem climb_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) (hal : S.toNat % 8 = 0)
    {seed : Bytes} {auth start leafIndex height : UInt64} (hh : height.toNat ≤ 32)
    (hauthw : auth.toNat + 16 * height.toNat ≤ 2 ^ 64)
    (hauth : auth.toNat + 16 * height.toNat ≤ S.toNat ∨ S.toNat + SCRATCH ≤ auth.toNat)
    (Sib : Nat → Bytes) :
    ∀ (n : Nat) (j : UInt64) (s : SvmState) (A : Adrs), height.toNat - j.toNat = n →
    PrefixHolds s S seed A →
    (∀ k, j.toNat ≤ k → k < height.toNat → s.readBytes (auth + (16 * k).toUInt64) 16 = Sib k) →
    ∃ s', climb S auth start leafIndex height j s = .ok () s' ∧
      s'.readBytes (S + 120) 16 =
        (((List.range' j.toNat n).map fun k => (Sib k, k)).foldl
          (climbStep SHA2_128s seed leafIndex.toNat)
          ({ A with word3 := start.toNat / 2 ^ j.toNat }, s.readBytes (S + 120) 16)).2 ∧
      (∃ w2 w3, PrefixHolds s' S seed { A with word2 := w2, word3 := w3 }) ∧
      Changes S ClimbScratch s s'
  | 0, j, s, A, hn, hP, _ => by
    have hj : ¬ j < height := by
      intro h; have := UInt64.lt_iff_toNat_lt.mp h; omega
    rw [SlhDsaProgram.climb, dite_neg' hj]
    exact ⟨s, rfl, rfl, ⟨A.word2, A.word3, hP⟩, Changes.refl _ _ _⟩
  | n + 1, j, s, A, hn, hP, hSib => by
    have hj : j < height := by apply UInt64.lt_iff_toNat_lt.mpr; omega
    have hj1 : (j + 1).toNat = j.toNat + 1 := LeanSVM.Loop.toNat_succ_of_lt hj
    have hjlt : j.toNat < 32 := by omega
    obtain ⟨s1, h1, hP1, hc1⟩ := setWord2_spec hS hP (j + 1)
    obtain ⟨s2, h2, hP2, hc2⟩ := setWord3_spec hS hP1 (start >>> (j + 1))
    -- the sibling
    have esib : auth + j * N64 = auth + (16 * j.toNat).toUInt64 := by
      congr 1; apply UInt64.toNat_inj.mp; simp [N64, UInt64.toNat_mul, Nat.toUInt64]; omega
    have hsibN : (auth + (16 * j.toNat).toUInt64).toNat = auth.toNat + 16 * j.toNat := by
      rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
    have hc12 := hc1.trans hc2
    have hsib2 : s2.readBytes (auth + (16 * j.toNat).toUInt64) 16 = Sib j.toNat := by
      rw [hc12.readBytes_outside (by omega) (by rw [hsibN]; unfold SCRATCH at *; omega)]
      exact hSib j.toNat (Nat.le_refl _) (by omega)
    have hcur2 : s2.readBytes (S + 120) 16 = s.readBytes (S + 120) 16 :=
      hc12.readBytes_scratch hS (a := 120) (n := 16) (by decide) (fun k h1 h2 hk => by omega)
    -- the address of this step, in the specification's terms
    have hw3 : (start >>> (j + 1)).toNat = start.toNat / 2 ^ j.toNat / 2 := by
      rw [u64_shr _ _ (by omega), hj1, Nat.pow_succ, Nat.div_div_eq_div_mul]
    let B : Adrs := { A with word3 := start.toNat / 2 ^ j.toNat }
    let B' : Adrs := { B with word2 := j.toNat + 1, word3 := B.word3 / 2 }
    have hB' : { { A with word2 := (j + 1).toNat } with word3 := (start >>> (j + 1)).toNat } = B' := by
      rw [hj1, hw3]
    rw [hB'] at hP2
    have hcond := u64_bit leafIndex j (by omega)
    -- the hash: left and right in the order bit `j` of the leaf index gives
    obtain ⟨s3, h3, hv3, hP3, hc3⟩ : ∃ s3,
        (if (leafIndex >>> j) &&& 1 == 0 then tweak2 S (S + Scratch.cur) (S + Scratch.cur)
            (auth + j * N64)
          else tweak2 S (S + Scratch.cur) (auth + j * N64) (S + Scratch.cur)) s2 = .ok () s3 ∧
        s3.readBytes (S + 120) 16 = (climbStep SHA2_128s seed leafIndex.toNat
          (B, s.readBytes (S + 120) 16) (Sib j.toNat, j.toNat)).2 ∧
        PrefixHolds s3 S seed B' ∧ Changes S (fun k => HashScratch k ∨ (120 ≤ k ∧ k < 136)) s2 s3 := by
      rw [hcond, esib]
      have hcurw : (S + 120).toNat + 16 ≤ 2 ^ 64 := by
        rw [scratch_add_toNat hS (o := 120) (by decide)]; unfold SCRATCH at hS; simp; omega
      have hcurD : (S + 120).toNat + 16 ≤ S.toNat + 280 ∨ S.toNat + 312 ≤ (S + 120).toNat := by
        rw [scratch_add_toNat hS (o := 120) (by decide)]; simp
      have hsibD : (auth + (16 * j.toNat).toUInt64).toNat + 16 ≤ S.toNat + 280 ∨
          S.toNat + 312 ≤ (auth + (16 * j.toNat).toUInt64).toNat := by
        rw [hsibN]; unfold SCRATCH at *; omega
      by_cases hb : leafIndex.toNat / 2 ^ j.toNat % 2 = 0
      · rw [decide_eq_true hb, ite_pos' rfl]
        obtain ⟨s3, h3, hv3, hP3, hc3⟩ := tweak2_at hS hal hP2 (o := 120)
          ⟨by decide, by decide, Or.inl (by decide)⟩ (S + 120) _ hcurw hcurD (by omega) hsibD
        refine ⟨s3, h3, ?_, hP3, by simpa using hc3⟩
        rw [hv3, hcur2, hsib2]; simp [climbStep, hb, B', B]
      · rw [decide_eq_false hb, ite_neg' (by simp)]
        obtain ⟨s3, h3, hv3, hP3, hc3⟩ := tweak2_at hS hal hP2 (o := 120)
          ⟨by decide, by decide, Or.inl (by decide)⟩ _ (S + 120) (by omega) hsibD hcurw hcurD
        refine ⟨s3, h3, ?_, hP3, by simpa using hc3⟩
        rw [hv3, hcur2, hsib2]; simp [climbStep, hb, B', B]
    -- the levels above
    have hc123 := hc12.trans hc3
    have hB'w : { B' with word3 := start.toNat / 2 ^ (j + 1).toNat } = B' := by
      rw [hj1, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have hSib3 : ∀ k, (j + 1).toNat ≤ k → k < height.toNat →
        s3.readBytes (auth + (16 * k).toUInt64) 16 = Sib k := by
      intro k hk1 hk2
      have hkN : (auth + (16 * k).toUInt64).toNat = auth.toNat + 16 * k := by
        rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
      rw [hc123.readBytes_outside (by omega) (by rw [hkN]; unfold SCRATCH at *; omega)]
      exact hSib k (by omega) hk2
    obtain ⟨s4, h4, hv4, ⟨w2, w3, hP4⟩, hc4⟩ :=
      climb_spec hS hal hh hauthw hauth Sib n (j + 1) s3 B' (by omega) hP3 hSib3
    refine ⟨s4, ?_, ?_, ⟨w2, w3, hP4⟩, ?_⟩
    · rw [SlhDsaProgram.climb, dite_pos' hj]
      simp only [Bind.bind, SolanaM.bind, h1, h2]
      by_cases hb : ((leafIndex >>> j &&& 1 == 0) = true)
      · rw [ite_pos' hb] at h3 ⊢; simp only [SolanaM.bind]; rw [h3]; exact h4
      · rw [ite_neg' hb] at h3 ⊢; simp only [SolanaM.bind]; rw [h3]; exact h4
    · rw [hv4, hB'w, List.range'_succ, List.map_cons, List.foldl_cons, ← hj1]
      congr 2
      show (B', s3.readBytes (S + 120) 16) = _
      rw [hv3]
      apply Prod.ext
      · show B' = _; simp only [climbStep]; split <;> rfl
      · rfl
    · exact (hc123.trans hc4).mono fun k hk => by unfold ClimbScratch HashScratch at *; omega

/-! ### Algorithm 11 -/

/-- Offsets `xmssPkFromSig` may change. -/
def XmssScratch (k : Nat) : Prop :=
  (64 ≤ k ∧ k < 86) ∨ HashScratch k ∨ (120 ≤ k ∧ k < 152) ∨ (184 ≤ k ∧ k < 219) ∨
    (360 ≤ k ∧ k < 920)

/-- Algorithm 11, `xmss_pkFromSig(idx, SIG_XMSS, M, PK.seed, ADRS)`, with `M` the 16 bytes of
`node`, `SIG_XMSS` the 704 bytes at `sigX` and `ADRS` the layer and tree given: the XMSS root
replaces `node`. -/
theorem xmssPkFromSig_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) (hal : S.toNat % 8 = 0)
    {seed : Bytes} {sigX : UInt64} (hsigw : sigX.toNat + 704 ≤ 2 ^ 64)
    (hsig : sigX.toNat + 704 ≤ S.toNat ∨ S.toNat + SCRATCH ≤ sigX.toNat)
    {s : SvmState} {A0 : Adrs} (hP : PrefixHolds s S seed A0) (layer tree idx : UInt64)
    (adrs : Adrs) (hl : adrs.layer = layer.toNat) (ht : adrs.tree = tree.toNat) :
    ∃ s', xmssPkFromSig S sigX layer tree idx s = .ok () s' ∧
      s'.readBytes (S + 136) 16 = SlhDsa.xmssPkFromSig SHA2_128s idx.toNat (s.readBytes sigX 704)
        (s.readBytes (S + 136) 16) seed adrs ∧
      (∃ A', PrefixHolds s' S seed A') ∧ Changes S XmssScratch s s' := by
  obtain ⟨s1, h1, hP1, hc1⟩ := setLayerAddress_spec hS hP layer
  obtain ⟨s2, h2, hP2, hc2⟩ := setTreeAddress_spec hS hP1 tree
  obtain ⟨s3, h3, hP3, hc3⟩ := setTypeAndClear_spec hS hP2 .wotsHash
  obtain ⟨s4, h4, hP4, hc4⟩ := setKeyPairAddress_spec hS hP3 idx
  -- the address the specification passes to `wots_pkFromSig`
  let a1 : Adrs := { adrs.setTypeAndClear WOTS_HASH with keypair := idx.toNat }
  have ha1 : { (({ { A0 with layer := layer.toNat } with tree := tree.toNat }).setTypeAndClear
      AdrsType.wotsHash.spec) with keypair := idx.toNat } = a1 := by
    simp only [a1, Adrs.setTypeAndClear, AdrsType.spec, hl, ht]
  rw [ha1] at hP4
  have hsigN : (sigX + (560 : Nat).toUInt64).toNat = sigX.toNat + 560 := by
    rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
  obtain ⟨s5, h5, hv5, hP5, hc5⟩ := wotsPkFromSig_spec hS hal (sig := sigX) (by omega)
    (by unfold SCRATCH at *; omega) hP4 idx rfl
  obtain ⟨s6, h6, hP6, hc6⟩ := setTypeAndClear_spec hS hP5 .tree
  let Sib : Nat → Bytes := fun k => s.readBytes (sigX + (560 : Nat).toUInt64 + (16 * k).toUInt64) 16
  have hc16 := (((hc1.trans hc2).trans hc3).trans hc4).trans (hc5.trans hc6)
  have hSib : ∀ k, (0 : UInt64).toNat ≤ k → k < HP64.toNat →
      s6.readBytes (sigX + WOTS_SIG_BYTES + (16 * k).toUInt64) 16 = Sib k := by
    intro k _ hk
    rw [show HP64.toNat = 9 from rfl] at hk
    have hkN : (sigX + WOTS_SIG_BYTES + (16 * k).toUInt64).toNat = sigX.toNat + 560 + 16 * k := by
      rw [UInt64.toNat_add, UInt64.toNat_add]; simp [WOTS_SIG_BYTES, Nat.toUInt64]; omega
    exact hc16.readBytes_outside (by omega) (by rw [hkN]; unfold SCRATCH at *; omega)
  obtain ⟨s7, h7, hv7, ⟨w2, w3, hP7⟩, hc7⟩ := climb_spec hS hal (auth := sigX + WOTS_SIG_BYTES)
    (start := idx) (leafIndex := idx) (height := HP64) (by decide)
    (by rw [UInt64.toNat_add]; simp [WOTS_SIG_BYTES, HP64]; omega)
    (by rw [UInt64.toNat_add]; simp [WOTS_SIG_BYTES, HP64]; unfold SCRATCH at *; omega)
    Sib 9 0 s6 _ rfl hP6 hSib
  obtain ⟨s8, h8, hv8, hc8⟩ := copy16_at hS (s := s7) (o := 136) (by decide) (S + 120)
    (by rw [scratch_add_toNat hS (o := 120) (by decide)]; unfold SCRATCH at hS; simp; omega)
    (by rw [scratch_add_toNat hS (o := 120) (by decide)]; simp)
  have e136 : (136 : UInt64).toNat = 136 := rfl
  rw [e136] at hc8
  refine ⟨s8, ?_, ?_, ⟨_, PrefixHolds.frame hS hP7 hc8 (fun k hk => by omega)⟩, ?_⟩
  · rw [SlhDsaProgram.xmssPkFromSig]
    simp only [Bind.bind, SolanaM.bind, h1, h2, h3, h4, h5, h6, h7]
    exact h8
  · have hcur6 : s6.readBytes (S + 120) 16 = s5.readBytes (S + 120) 16 :=
      hc6.readBytes_scratch hS (a := 120) (n := 16) (by decide) (fun k h1 h2 hk => by omega)
    have hc14 := ((hc1.trans hc2).trans hc3).trans hc4
    have hsig4 : s4.readBytes sigX 560 = s.readBytes sigX 560 :=
      hc14.readBytes_outside (by omega) (by unfold SCRATCH at *; omega)
    have hnode4 : s4.readBytes (S + 136) 16 = s.readBytes (S + 136) 16 :=
      hc14.readBytes_scratch hS (a := 136) (n := 16) (by decide) (fun k h1 h2 hk => by omega)
    rw [hv8, hv7, hcur6, hv5, hsig4, hnode4]
    simp only [SlhDsa.xmssPkFromSig, SlhDsa.climb, show SHA2_128s.n = 16 from rfl]
    rw [show SHA2_128s.len * 16 = 560 from rfl]
    rw [← readBytes_take s sigX (show 560 ≤ 704 by decide),
      readBytes_drop s sigX (show 560 ≤ 704 by decide),
      show 704 - 560 = 16 * 9 from rfl, chunks_readBytes s _ 16 9 (by decide), zipIdx_map_range,
      List.range_eq_range']
    simp only [UInt64.toNat_zero, Nat.pow_zero, Nat.div_one]
    rfl
  · exact ((hc16.trans hc7).trans hc8).mono fun k hk => by
      unfold XmssScratch WotsScratch ClimbScratch HashScratch at *; omega

/-! ### Algorithm 13 -/

/-- The hypertree as the program walks it: layer `j` signs the node with the XMSS signature
`sigs j`, at leaf `leaf j` of tree `idxTree / 2^(9j)`. -/
def htLoop (seed : Bytes) (sigs : Nat → Bytes) (idxTree idxLeaf : Nat) : Nat → Nat → Bytes → Bytes
  | _, 0, node => node
  | j, n + 1, node =>
    htLoop seed sigs idxTree idxLeaf (j + 1) n
      (SlhDsa.xmssPkFromSig SHA2_128s (if j = 0 then idxLeaf else idxTree / 2 ^ (9 * (j - 1)) % 2 ^ 9)
        (sigs j) node seed { layer := j, tree := idxTree / 2 ^ (9 * j) })

/-- The fold of Algorithm 13, lines 9 to 14, from layer `a + 1`. -/
theorem htLayer_fold (seed : Bytes) (sigs : Nat → Bytes) (idxTree idxLeaf : Nat) :
    ∀ (n a : Nat) (node : Bytes),
    ((List.range' a n).map fun m => (sigs (m + 1), m)).foldl (htLayer SHA2_128s seed)
        (node, idxTree / 2 ^ (9 * a)) =
      (htLoop seed sigs idxTree idxLeaf (a + 1) n node, idxTree / 2 ^ (9 * (a + n)))
  | 0, a, node => by simp [htLoop]
  | n + 1, a, node => by
    rw [List.range'_succ, List.map_cons, List.foldl_cons]
    have hstep : htLayer SHA2_128s seed (node, idxTree / 2 ^ (9 * a)) (sigs (a + 1), a) =
        (SlhDsa.xmssPkFromSig SHA2_128s (idxTree / 2 ^ (9 * a) % 2 ^ 9) (sigs (a + 1)) node seed
          { layer := a + 1, tree := idxTree / 2 ^ (9 * (a + 1)) }, idxTree / 2 ^ (9 * (a + 1))) := by
      simp only [htLayer, show SHA2_128s.hp = 9 from rfl, Nat.div_div_eq_div_mul, ← Nat.pow_add,
        show 9 * a + 9 = 9 * (a + 1) by omega]
    rw [hstep, htLayer_fold seed sigs idxTree idxLeaf n (a + 1)]
    simp only [htLoop, show a + 1 - 1 = a by omega, ite_neg' (show a + 1 ≠ 0 by omega),
      show a + 1 + n = a + (n + 1) by omega]

/-- Algorithm 13, `ht_verify`, over a 4,928-byte hypertree signature read as the program reads
it. -/
theorem htVerify_eq (s : SvmState) (sigHt : UInt64) (M seed root : Bytes) (idxTree idxLeaf : Nat) :
    htVerify SHA2_128s M (s.readBytes sigHt 4928) seed idxTree idxLeaf root =
      (htLoop seed (fun j => s.readBytes (sigHt + (704 * j).toUInt64) 704) idxTree idxLeaf 0 7 M
        == root) := by
  simp only [htVerify, show (SHA2_128s.hp + SHA2_128s.len) * SHA2_128s.n = 704 from rfl]
  rw [show (4928 : Nat) = 704 * 7 from rfl, chunks_readBytes s sigHt 704 7 (by decide)]
  have hdrop : ((List.range 7).map fun j => s.readBytes (sigHt + (704 * j).toUInt64) 704).drop 1 =
      (List.range 6).map fun m => s.readBytes (sigHt + (704 * (m + 1)).toUInt64) 704 := by
    rw [show (7 : Nat) = 6 + 1 from rfl, List.range_succ_eq_map]; simp
  rw [hdrop, zipIdx_map_range, show List.range 6 = List.range' 0 6 from List.range_eq_range',
    show List.range 7 = 0 :: (List.range 6).map Nat.succ by
      rw [show (7 : Nat) = 6 + 1 from rfl, List.range_succ_eq_map], List.map_cons, List.headD_cons]
  have hf := htLayer_fold seed (fun j => s.readBytes (sigHt + (704 * j).toUInt64) 704) idxTree idxLeaf 6 0
    (SlhDsa.xmssPkFromSig SHA2_128s idxLeaf (s.readBytes (sigHt + (704 * 0).toUInt64) 704) M seed
      { tree := idxTree })
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] at hf
  simp only [Nat.mul_zero]
  rw [hf]
  conv => rhs; rw [htLoop]
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  rfl

theorem u64_mask9 (x : UInt64) : (x &&& ((1 <<< HP64) - 1)).toNat = x.toNat % 2 ^ 9 := by
  rw [UInt64.toNat_and, show ((1 <<< HP64) - 1 : UInt64).toNat = 2 ^ 9 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- Algorithm 13, lines 1 to 14, from layer `j`: `node` becomes the root the remaining layers
reach. -/
theorem htLayers_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) (hal : S.toNat % 8 = 0)
    {seed : Bytes} {sigHt idxTree idxLeaf : UInt64} (hsigw : sigHt.toNat + 4928 ≤ 2 ^ 64)
    (hsig : sigHt.toNat + 4928 ≤ S.toNat ∨ S.toNat + SCRATCH ≤ sigHt.toNat)
    (Sigs : Nat → Bytes) :
    ∀ (n : Nat) (j : UInt64) (s : SvmState) (A : Adrs), D64.toNat - j.toNat = n →
    PrefixHolds s S seed A →
    (∀ k, j.toNat ≤ k → k < 7 → s.readBytes (sigHt + (704 * k).toUInt64) 704 = Sigs k) →
    ∃ s', htLayers S sigHt idxTree idxLeaf j s = .ok () s' ∧
      s'.readBytes (S + 136) 16 =
        htLoop seed Sigs idxTree.toNat idxLeaf.toNat j.toNat n (s.readBytes (S + 136) 16) ∧
      (∃ A', PrefixHolds s' S seed A') ∧ Changes S XmssScratch s s'
  | 0, j, s, A, hn, hP, _ => by
    rw [show D64.toNat = 7 from rfl] at hn
    have hj : ¬ j < D64 := by
      intro h; have := UInt64.lt_iff_toNat_lt.mp h; rw [show D64.toNat = 7 from rfl] at this; omega
    rw [htLayers, dite_neg' hj]
    exact ⟨s, rfl, rfl, ⟨A, hP⟩, Changes.refl _ _ _⟩
  | n + 1, j, s, A, hn, hP, hSigs => by
    rw [show D64.toNat = 7 from rfl] at hn
    have hj : j < D64 := by
      apply UInt64.lt_iff_toNat_lt.mpr; rw [show D64.toNat = 7 from rfl]; omega
    have hj1 : (j + 1).toNat = j.toNat + 1 := LeanSVM.Loop.toNat_succ_of_lt hj
    let leaf : UInt64 := if j == 0 then idxLeaf else (idxTree >>> ((j - 1) * HP64)) &&& ((1 <<< HP64) - 1)
    have hjm9 : (j * HP64).toNat = 9 * j.toNat := by
      rw [UInt64.toNat_mul, show HP64.toNat = 9 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    have hleaf : leaf.toNat =
        if j.toNat = 0 then idxLeaf.toNat else idxTree.toNat / 2 ^ (9 * (j.toNat - 1)) % 2 ^ 9 := by
      by_cases h0 : j.toNat = 0
      · have : j = 0 := UInt64.toNat_inj.mp h0
        simp [leaf, this]
      · have hne : (j == 0) = false := by simp; intro h; exact h0 (by rw [h]; rfl)
        have hj1' : (j - 1).toNat = j.toNat - 1 :=
          UInt64.toNat_sub_of_le j 1 (UInt64.le_iff_toNat_le.mpr (by simp; omega))
        have hjm : ((j - 1) * HP64).toNat = 9 * (j.toNat - 1) := by
          rw [UInt64.toNat_mul, hj1', show HP64.toNat = 9 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
        simp only [leaf, hne, ite_neg' (by simp : ¬ (false = true)), ite_neg' h0, u64_mask9]
        rw [u64_shr _ _ (by omega), hjm]
    have htree : (idxTree >>> (j * HP64)).toNat = idxTree.toNat / 2 ^ (9 * j.toNat) := by
      rw [u64_shr _ _ (by omega), hjm9]
    have hsigX : sigHt + j * XMSS_BYTES = sigHt + (704 * j.toNat).toUInt64 := by
      congr 1; apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mul, show XMSS_BYTES.toNat = 704 from rfl, Nat.mod_eq_of_lt (by omega)]
      simp [Nat.toUInt64]; omega
    have hsigXN : (sigHt + (704 * j.toNat).toUInt64).toNat = sigHt.toNat + 704 * j.toNat := by
      rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
    obtain ⟨s1, h1, hv1, ⟨A1, hP1⟩, hc1⟩ := xmssPkFromSig_spec hS hal (sigX := sigHt + (704 * j.toNat).toUInt64)
      (by omega) (by rw [hsigXN]; unfold SCRATCH at *; omega) hP j (idxTree >>> (j * HP64)) leaf
      { layer := j.toNat, tree := idxTree.toNat / 2 ^ (9 * j.toNat) } rfl htree.symm
    have hSigs1 : ∀ k, (j + 1).toNat ≤ k → k < 7 →
        s1.readBytes (sigHt + (704 * k).toUInt64) 704 = Sigs k := by
      intro k hk1 hk2
      have hkN : (sigHt + (704 * k).toUInt64).toNat = sigHt.toNat + 704 * k := by
        rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
      rw [hc1.readBytes_outside (by omega) (by rw [hkN]; unfold SCRATCH at *; omega)]
      exact hSigs k (by omega) hk2
    obtain ⟨s2, h2, hv2, hP2, hc2⟩ := htLayers_spec hS hal hsigw hsig Sigs n (j + 1) s1 A1
      (by rw [show D64.toNat = 7 from rfl, hj1]; omega) hP1 hSigs1
    refine ⟨s2, ?_, ?_, hP2, (hc1.trans hc2).mono fun k hk => hk.elim id id⟩
    · rw [htLayers, dite_pos' hj]
      simp only [Bind.bind, SolanaM.bind, hsigX]
      rw [h1]; exact h2
    · rw [hv2, hv1, hj1, hleaf, hSigs j.toNat (Nat.le_refl _) (by omega)]
      rfl

/-! ### Algorithm 17 -/

/-- Algorithm 17, line 1: index `i` of `base_2b(md, a, k)`, read from the digest in `digest`. -/
theorem forsIndex_spec {S : UInt64} (s : SvmState) (i : UInt64) (hi : i.toNat < 14) :
    ∃ v : UInt64, forsIndex S i s = .ok v s ∧
      v.toNat = (base2b ((s.readBytes (S + 152) 32).take 21) 12 14)[i.toNat]'(by simp [base2b]; omega) := by
  have hbit : (i * A64).toNat = 12 * i.toNat := by
    rw [UInt64.toNat_mul, show A64.toNat = 12 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hq : ((i * A64) >>> 3).toNat = 12 * i.toNat / 8 := by
    rw [u64_shr _ _ (by decide), hbit]; rfl
  have hr : ((i * A64) &&& 7).toNat = 12 * i.toNat % 8 := by
    rw [UInt64.toNat_and, hbit, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hr48 : 12 * i.toNat % 8 = 0 ∨ 12 * i.toNat % 8 = 4 := by omega
  have hshift : (16 - ((i * A64) &&& 7) - A64).toNat = 4 - 12 * i.toNat % 8 := by
    have h1 : ((i * A64) &&& 7) ≤ 16 := UInt64.le_iff_toNat_le.mpr (by rw [hr]; simp; omega)
    rw [UInt64.toNat_sub_of_le, UInt64.toNat_sub_of_le _ _ h1, hr, show A64.toNat = 12 from rfl]
    · simp; omega
    · apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_sub_of_le _ _ h1, hr, show A64.toNat = 12 from rfl]; simp; omega
  obtain ⟨w, hw, hwv⟩ := loadBe16_run s (S + Scratch.digest + ((i * A64) >>> 3))
  refine ⟨(w >>> (16 - (i * A64 &&& 7) - A64)) &&& ((1 <<< A64) - 1), ?_, ?_⟩
  · simp only [forsIndex, Bind.bind, SolanaM.bind]; rw [hw]; rfl
  · rw [UInt64.toNat_and, show ((1 <<< A64) - 1 : UInt64).toNat = 2 ^ 12 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, u64_shr _ _ (by rw [hshift]; omega), hshift, hwv,
      base2b_fors _ (by simp [readBytes_length]) _ hi]
    congr 3
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega),
      readBytes_drop s _ (show 12 * i.toNat / 8 ≤ 32 by omega), ← readBytes_take s _ (by omega)]
    congr 1
    rw [UInt64.add_assoc, UInt64.add_assoc]; congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_add, hq]; simp [Nat.toUInt64]; rfl

/-- FORS root `k` (Algorithm 17, lines 2 to 20), from the tree's 208 signature bytes `T` and the
digest `Dg`. -/
def forsRoot (seed : Bytes) (F : Adrs) (Dg T : Bytes) (k : Nat) : Bytes :=
  let index := (base2b (Dg.take 21) 12 14).getD k 0
  let a' : Adrs := { F with word2 := 0, word3 := k * 2 ^ 12 + index }
  SlhDsa.climb SHA2_128s seed a' index (thash SHA2_128s seed a' (T.take 16))
    (chunks (T.drop 16) 16)

/-- Offsets `forsRoots` may change from tree `i` on. -/
def ForsScratch (i : Nat) (k : Nat) : Prop :=
  (78 ≤ k ∧ k < 86) ∨ HashScratch k ∨ (120 ≤ k ∧ k < 136) ∨ (360 + 16 * i ≤ k ∧ k < 584)

theorem base2b_fors_lt (Dg : Bytes) (k : Nat) (hk : k < 14) :
    (base2b (Dg.take 21) 12 14).getD k 0 < 4096 := by
  simp [base2b, List.getD_eq_getElem?_getD, hk]; exact Nat.mod_lt _ (by decide)

/-- Algorithm 17, lines 2 to 20, from tree `i`: each root lands in its slot of `ends`. -/
theorem forsRoots_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) (hal : S.toNat % 8 = 0)
    {seed : Bytes} {sigF : UInt64} (hsigw : sigF.toNat + 2912 ≤ 2 ^ 64)
    (hsig : sigF.toNat + 2912 ≤ S.toNat ∨ S.toNat + SCRATCH ≤ sigF.toNat)
    (F : Adrs) (Dg : Bytes) (T : Nat → Bytes) :
    ∀ (n : Nat) (i : UInt64) (s : SvmState) (w2 w3 : Nat), K64.toNat - i.toNat = n →
    PrefixHolds s S seed { F with word2 := w2, word3 := w3 } →
    s.readBytes (S + 152) 32 = Dg →
    (∀ k, i.toNat ≤ k → k < 14 → s.readBytes (sigF + (208 * k).toUInt64) 208 = T k) →
    ∃ s', forsRoots S sigF i s = .ok () s' ∧
      s'.readBytes (S + (360 + 16 * i.toNat).toUInt64) (16 * n) =
        ((List.range' i.toNat n).map fun k => forsRoot seed F Dg (T k) k).flatten ∧
      (∃ w2 w3, PrefixHolds s' S seed { F with word2 := w2, word3 := w3 }) ∧
      Changes S (ForsScratch i.toNat) s s'
  | 0, i, s, w2, w3, hn, hP, _, _ => by
    rw [show K64.toNat = 14 from rfl] at hn
    have hi : ¬ i < K64 := by
      intro h; have := UInt64.lt_iff_toNat_lt.mp h; rw [show K64.toNat = 14 from rfl] at this; omega
    rw [forsRoots, dite_neg' hi]
    exact ⟨s, rfl, by simp [SvmState.readBytes], ⟨w2, w3, hP⟩, Changes.refl _ _ _⟩
  | n + 1, i, s, w2, w3, hn, hP, hDg, hT => by
    rw [show K64.toNat = 14 from rfl] at hn
    have hi : i < K64 := by
      apply UInt64.lt_iff_toNat_lt.mpr; rw [show K64.toNat = 14 from rfl]; omega
    have hi1 : (i + 1).toNat = i.toNat + 1 := LeanSVM.Loop.toNat_succ_of_lt hi
    obtain ⟨v, hv, hvv⟩ := forsIndex_spec (S := S) s i (by omega)
    let index := (base2b (Dg.take 21) 12 14).getD i.toNat 0
    have hidx : v.toNat = index := by
      rw [hvv, hDg]
      simp only [index, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by simp [base2b]; omega), Option.getD_some]
    have hidxlt : index < 4096 := base2b_fors_lt Dg i.toNat (by omega)
    have hstart : ((i <<< A64) + v).toNat = i.toNat * 2 ^ 12 + index := by
      rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, show A64.toNat % 64 = 12 from rfl,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show i.toNat * 2 ^ 12 < 2 ^ 64 by omega), hidx]
      exact Nat.mod_eq_of_lt (by omega)
    -- this tree's signature bytes
    let tree : UInt64 := sigF + (208 * i.toNat).toUInt64
    have htree : sigF + i * FORS_TREE_BYTES = tree := by
      congr 1; apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mul, show FORS_TREE_BYTES.toNat = 208 from rfl, Nat.mod_eq_of_lt (by omega)]
      simp [Nat.toUInt64]; omega
    have htreeN : tree.toNat = sigF.toNat + 208 * i.toNat := by
      show (sigF + (208 * i.toNat).toUInt64).toNat = _
      rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
    obtain ⟨s1, h1, hP1, hc1⟩ := setWord2_spec hS hP 0
    obtain ⟨s2, h2, hP2, hc2⟩ := setWord3_spec hS hP1 ((i <<< A64) + v)
    let a' : Adrs := { F with word2 := 0, word3 := i.toNat * 2 ^ 12 + index }
    have ha' : { { { F with word2 := w2, word3 := w3 } with word2 := (0 : UInt64).toNat } with
        word3 := ((i <<< A64) + v).toNat } = a' := by
      rw [hstart]; rfl
    rw [ha'] at hP2
    have hc12 := hc1.trans hc2
    have hTi : s.readBytes tree 208 = T i.toNat := hT i.toNat (Nat.le_refl _) (by omega)
    have hleaf2 : s2.readBytes tree 16 = (T i.toNat).take 16 := by
      rw [hc12.readBytes_outside (by omega) (by rw [htreeN]; unfold SCRATCH at *; omega), ← hTi]
      exact readBytes_take s tree (by decide)
    obtain ⟨s3, h3, hv3, hP3, hc3⟩ := tweak1_at hS hal hP2 (o := 120)
      ⟨by decide, by decide, Or.inl (by decide)⟩ tree N64
      (by rw [show N64.toNat = 16 from rfl]; omega)
      (by rw [show N64.toNat = 16 from rfl, htreeN]; unfold SCRATCH at *; omega)
    have e120 : (120 : UInt64).toNat = 120 := rfl
    rw [e120] at hc3
    -- the authentication path: 12 siblings after the leaf secret
    let Sib : Nat → Bytes := fun k => s.readBytes (tree + N64 + (16 * k).toUInt64) 16
    have hc123 := hc12.trans hc3
    have hSib : ∀ k, (0 : UInt64).toNat ≤ k → k < A64.toNat →
        s3.readBytes (tree + N64 + (16 * k).toUInt64) 16 = Sib k := by
      intro k _ hk
      rw [show A64.toNat = 12 from rfl] at hk
      have hkN : (tree + N64 + (16 * k).toUInt64).toNat = sigF.toNat + 208 * i.toNat + 16 + 16 * k := by
        rw [UInt64.toNat_add, UInt64.toNat_add, htreeN]; simp [N64, Nat.toUInt64]; omega
      exact hc123.readBytes_outside (by omega) (by rw [hkN]; unfold SCRATCH at *; omega)
    have hauthN : (tree + N64).toNat = sigF.toNat + 208 * i.toNat + 16 := by
      rw [UInt64.toNat_add, htreeN, show N64.toNat = 16 from rfl]; omega
    obtain ⟨s4, h4, hv4, ⟨w2', w3', hP4⟩, hc4⟩ := climb_spec hS hal (auth := tree + N64)
      (start := (i <<< A64) + v) (leafIndex := v) (height := A64) (by decide)
      (by rw [hauthN, show A64.toNat = 12 from rfl]; omega)
      (by rw [hauthN, show A64.toNat = 12 from rfl]; unfold SCRATCH at *; omega)
      Sib 12 0 s3 a' rfl hP3 hSib
    -- the root into its slot
    let o : UInt64 := Scratch.ends + i * N64
    have ho : o.toNat = 360 + 16 * i.toNat := by
      show (360 + i * 16 : UInt64).toNat = _; simp [UInt64.toNat_add, UInt64.toNat_mul]; omega
    obtain ⟨s5, h5, hv5, hc5⟩ := copy16_at hS (s := s4) (o := o) (by rw [ho]; unfold SCRATCH; omega)
      (S + 120) (by rw [scratch_add_toNat hS (o := 120) (by decide)]; unfold SCRATCH at hS; simp; omega)
      (by rw [scratch_add_toNat hS (o := 120) (by decide), ho]; simp; omega)
    have hc15 := (hc123.trans hc4).trans hc5
    have hP5 := PrefixHolds.frame hS hP4 hc5 (fun k hk => by rw [ho] at hk; omega)
    have hDg5 : s5.readBytes (S + 152) 32 = Dg := by
      have := hc15.readBytes_scratch hS (a := 152) (n := 32) (by decide)
        (fun k h1 h2 hk => by unfold ClimbScratch HashScratch at hk; rw [ho] at hk; omega)
      exact this.trans hDg
    have hT5 : ∀ k, (i + 1).toNat ≤ k → k < 14 → s5.readBytes (sigF + (208 * k).toUInt64) 208 = T k := by
      intro k hk1 hk2
      have hkN : (sigF + (208 * k).toUInt64).toNat = sigF.toNat + 208 * k := by
        rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega
      rw [hc15.readBytes_outside (by omega) (by rw [hkN]; unfold SCRATCH at *; omega)]
      exact hT k (by omega) hk2
    obtain ⟨s6, h6, hv6, hP6, hc6⟩ := forsRoots_spec hS hal hsigw hsig F Dg T n (i + 1) s5 w2' w3'
      (by rw [show K64.toNat = 14 from rfl, hi1]; omega) hP5 hDg5 hT5
    refine ⟨s6, ?_, ?_, hP6, ?_⟩
    · rw [forsRoots, dite_pos' hi]
      simp only [Bind.bind, SolanaM.bind, hv, htree, h1, h2, h3, h4]
      rw [show S + Scratch.ends + i * N64 = S + o from UInt64.add_assoc _ _ _,
        show S + Scratch.cur = S + 120 from rfl, h5]
      exact h6
    · -- this root, then the rest
      have hslot : S + (360 + 16 * i.toNat).toUInt64 = S + o := by
        congr 1; apply UInt64.toNat_inj.mp; rw [ho]; simp [Nat.toUInt64]; omega
      have hnext : S + o + (16 : Nat).toUInt64 = S + (360 + 16 * (i + 1).toNat).toUInt64 := by
        rw [UInt64.add_assoc, hi1]; congr 1
        apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, Nat.toUInt64]; rw [ho]; omega
      have hfirst : s6.readBytes (S + o) 16 = s5.readBytes (S + o) 16 := by
        have := hc6.readBytes_scratch hS (a := o.toNat) (n := 16) (by rw [ho]; unfold SCRATCH; omega)
          (fun k h1 h2 hk => by unfold ForsScratch HashScratch at hk; rw [hi1] at hk; omega)
        rwa [show S + o.toNat.toUInt64 = S + o by simp [Nat.toUInt64]] at this
      have hcur3 : s3.readBytes (S + 120) 16 = thash SHA2_128s seed a' ((T i.toNat).take 16) := by
        rw [hv3, show N64.toNat = 16 from rfl, hleaf2]
      rw [hslot, show 16 * (n + 1) = 16 + 16 * n by omega, readBytes_add, hfirst, hv5, hv4, hcur3,
        hnext, hv6, hi1, List.range'_succ (s := i.toNat), List.map_cons, List.flatten_cons]
      congr 1
      -- the root, against Algorithm 17
      simp only [forsRoot, SlhDsa.climb]
      rw [← hTi, readBytes_drop s tree (show 16 ≤ 208 by decide), show 208 - 16 = 16 * 12 from rfl,
        chunks_readBytes s _ 16 12 (by decide), zipIdx_map_range, List.range_eq_range']
      simp only [UInt64.toNat_zero, Nat.pow_zero, Nat.div_one, hstart, hidx]
      rfl
    · exact (hc15.trans hc6).mono fun k hk => by
        unfold ForsScratch ClimbScratch HashScratch at *; rw [hi1] at hk; rw [ho] at hk; omega

end SlhDsaProof
