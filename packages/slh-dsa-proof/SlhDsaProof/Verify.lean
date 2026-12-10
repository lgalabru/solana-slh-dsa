import SlhDsaProof.Message

/-!
# The equivalence: the on-chain verifier computes FIPS 205

`verify_spec`: for every memory state in which the scratch region is aligned, does not wrap, and
does not overlap the public key, the context, the message or the signature, the program's
`verify` succeeds exactly when `SlhDsa.verify SHA2_128s` accepts the bytes it reads, and fails
with `invalidSignature` otherwise.

`processVerify_spec` lifts it to the `Verify` instruction: for a buffer the program accepts and
well-formed instruction data, the instruction succeeds exactly when FIPS 205's `slh_verify`
accepts the public key, context, signature and message, including a signature of the wrong
length, which both reject.
-/

open LeanSVM LeanSVM.Verify SlhDsa SlhDsaProgram

namespace SlhDsaProof

theorem toByte_zero (n : Nat) : toByte 0 n = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [toByte_succ, ih, List.replicate_succ]; simp [Nat.toUInt8]

set_option maxHeartbeats 1000000 in
/-- Algorithm 24, `slh_verify(M, SIG, ctx, PK)`, for SLH-DSA-SHA2-128s: `verify` succeeds exactly
when the specification accepts. -/
theorem verify_spec {S : UInt64} (hS : S.toNat + SCRATCH < 2 ^ 64) (hal : S.toNat % 8 = 0)
    (s : SvmState) (pk ctx msg msgLen sig : UInt64)
    (hpk : Outside S pk 32) (hctx : Outside S ctx (1 + (s.readU8 ctx).toNat))
    (hmsg : Outside S msg msgLen.toNat) (hsig : Outside S sig 7856) :
    ∃ s', verify S pk ctx msg msgLen sig s =
      if SlhDsa.verify SHA2_128s (s.readBytes msg msgLen.toNat) (s.readBytes sig 7856)
          (s.readBytes (ctx + 1) (s.readU8 ctx).toNat) (s.readBytes pk 32)
      then .ok () s' else .err SlhDsaError.invalidSignature.err s' := by
  have hS' := hS; unfold SCRATCH at hS'
  have hpk' := hpk; have hctx' := hctx; have hmsg' := hmsg; have hsig' := hsig
  unfold Outside at hpk' hctx' hmsg' hsig'; unfold SCRATCH at hpk' hctx' hmsg' hsig'
  -- the prologue, and `PK.seed` into the prefix
  obtain ⟨s1, h1, z1, zz1, c1⟩ := forU8Zero_spec hS s
  obtain ⟨s2, h2, v2, c2⟩ := copy16_at hS (s := s1) (o := Scratch.«prefix») (by decide) pk (by omega)
    (by simp [Scratch.«prefix»]; omega)
  have c12 := c1.trans c2
  have hz2 : s2.readBytes (S + 256) 4 = [0, 0, 0, 0] := by
    rw [show S + 256 = S + (256 : Nat).toUInt64 from rfl,
      c2.readBytes_scratch hS (a := 256) (n := 4) (by decide) (fun k h1 h2 hk => by
        simp [Scratch.«prefix»] at hk; omega),
      readBytes_take s1 _ (show 4 ≤ 8 by decide)]
    show List.take 4 (s1.readBytes (S + 256) 8) = _
    rw [zz1]; rfl
  have hout2 : ∀ p n, p.toNat + n ≤ 2 ^ 64 → (p.toNat + n ≤ S.toNat ∨ S.toNat + 920 ≤ p.toNat) →
      s2.readBytes p n = s.readBytes p n := fun p n h1 h2 =>
    c12.readBytes_outside h1 (by unfold SCRATCH; omega)
  have hctxb : s2.readU8 ctx = s.readU8 ctx := by
    have := hout2 ctx 1 (by omega) (by omega)
    simpa [SvmState.readBytes] using this
  -- `H_msg`
  obtain ⟨s3, h3, d3, c3⟩ := hMsg_spec hS hal s2 sig pk ctx msg msgLen
    ⟨by omega, by unfold SCRATCH; omega⟩ hpk (by rw [hctxb]; exact hctx) hmsg hz2
  rw [hctxb] at d3
  rw [hout2 sig 16 (by omega) (by omega), hout2 pk 32 (by omega) (by omega),
    hout2 ctx _ (by omega) (by omega), hout2 msg _ (by omega) (by omega)] at d3
  generalize hD : Sha256.hash (s.readBytes sig 16 ++ (s.readBytes pk 32).take 16 ++
    Sha256.hash (s.readBytes sig 16 ++ s.readBytes pk 32 ++ [0] ++
      s.readBytes ctx (1 + (s.readU8 ctx).toNat) ++ s.readBytes msg msgLen.toNat) ++ [0, 0, 0, 0]) = D at d3
  have hDlen : D.length = 32 := by rw [← hD]; exact Sha256.hash_length _
  -- the tree and leaf indices (Algorithm 20, lines 10 to 13)
  have edt : S + Scratch.digest + MD_BYTES = S + (152 + 21 : Nat).toUInt64 := by
    rw [UInt64.add_assoc]; rfl
  have edl : S + Scratch.digest + MD_BYTES + 7 = S + (152 + 28 : Nat).toUInt64 := by
    rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
  obtain ⟨t, ht, htv⟩ := loadBe56_run s3 (S + Scratch.digest + MD_BYTES)
  obtain ⟨u, hu, huv⟩ := loadBe16_run s3 (S + Scratch.digest + MD_BYTES + 7)
  have hdrop : ∀ k n, k + n ≤ 32 → s3.readBytes (S + (152 + k : Nat).toUInt64) n = (D.drop k).take n := by
    intro k n hkn
    rw [← d3, show S + 152 = S + (152 : Nat).toUInt64 from rfl,
      readBytes_drop s3 _ (show k ≤ 32 by omega), ← readBytes_take s3 _ (show n ≤ 32 - k by omega),
      UInt64.add_assoc, ← toUInt64_add]
  rw [edt, hdrop 21 7 (by decide)] at htv
  rw [edl, hdrop 28 2 (by decide)] at huv
  let idxTree := t &&& ((1 <<< TREE_BITS) - 1)
  let idxLeaf := u &&& ((1 <<< HP64) - 1)
  have hidxTree : idxTree.toNat = toInt ((D.drop 21).take 7) % 2 ^ 54 := by
    show (t &&& ((1 <<< TREE_BITS) - 1)).toNat = _
    rw [UInt64.toNat_and, show ((1 <<< TREE_BITS) - 1 : UInt64).toNat = 2 ^ 54 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, htv]
  have hidxLeaf : idxLeaf.toNat = toInt ((D.drop 28).take 2) % 2 ^ 9 := by
    show (u &&& ((1 <<< HP64) - 1)).toNat = _
    rw [u64_mask9, huv]
  -- the prefix, now complete: `PK.seed`, 48 zero bytes, whatever address bytes were there
  obtain ⟨s4, h4, a4, l4, c4⟩ := setSlice_spec hS s3 0 (by decide) (S + Scratch.«prefix») Scratch.prefix_LEN
  let seed := s.readBytes pk 16
  let G := s4.readBytes (S + 64) 22
  have c34 := c3.trans c4
  have hP4 : PrefixHolds s4 S seed (adrsOf G) := by
    refine ⟨?_, by simpa using a4, by simpa using l4⟩
    have hseed4 : s4.readBytes S 16 = seed := by
      have := c34.readBytes_off hS (o := 0) (n := 16) (by decide) (fun k h1 h2 hk => by
        unfold HMsgScratch at hk; simp at h1 h2; omega)
      simp only [UInt64.add_zero] at this
      rw [this]
      have v2' := v2; simp only [Scratch.«prefix», UInt64.add_zero] at v2'
      rw [v2', c1.readBytes_outside (by omega) (by unfold SCRATCH; omega)]
    have hz4 : s4.readBytes (S + 16) 48 = toByte 0 48 := by
      have := c34.readBytes_off hS (o := 16) (n := 48) (by decide) (fun k h1 h2 hk => by
        unfold HMsgScratch at hk; simp at h1 h2; omega)
      rw [this, c2.readBytes_off hS (o := 16) (n := 48) (by decide) (fun k h1 h2 hk => by
        simp [Scratch.«prefix»] at hk h1 h2; omega), z1, toByte_zero]
    rw [show (86 : Nat) = 16 + (48 + 22) from rfl, readBytes_add, readBytes_add, hseed4,
      show S + (16 : Nat).toUInt64 = S + 16 from rfl, hz4,
      show S + 16 + (48 : Nat).toUInt64 = S + 64 by rw [UInt64.add_assoc]; rfl,
      compress_adrsOf G (readBytes_length _ _ _), List.append_assoc]
  -- the FORS address (Algorithm 20, line 14)
  obtain ⟨s5, h5, hP5, c5⟩ := setLayerAddress_spec hS hP4 0
  obtain ⟨s6, h6, hP6, c6⟩ := setTreeAddress_spec hS hP5 idxTree
  obtain ⟨s7, h7, hP7, c7⟩ := setTypeAndClear_spec hS hP6 .forsTree
  obtain ⟨s8, h8, hP8, c8⟩ := setKeyPairAddress_spec hS hP7 idxLeaf
  let F : Adrs := { tree := idxTree.toNat, type := FORS_TREE, keypair := idxLeaf.toNat }
  have hF : { (({ { adrsOf G with layer := (0 : UInt64).toNat } with tree := idxTree.toNat }).setTypeAndClear
      AdrsType.forsTree.spec) with keypair := idxLeaf.toNat } = { F with word2 := 0, word3 := 0 } := rfl
  rw [hF] at hP8
  have c38 := c4.trans ((c5.trans c6).trans (c7.trans c8))
  -- the FORS roots
  have hsigF : Outside S (sig + N64) 2912 := by
    unfold Outside SCRATCH; rw [UInt64.toNat_add, show N64.toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  have hsigFN : (sig + N64).toNat = sig.toNat + 16 := by
    rw [UInt64.toNat_add, show N64.toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  have c18 := (c12.trans c3).trans c38
  have hDg : s8.readBytes (S + 152) 32 = D := by
    rw [← d3]
    exact c38.readBytes_off hS (o := 152) (n := 32) (by decide) (fun k h1 h2 hk => by simp at h1 h2; omega)
  let T : Nat → Bytes := fun k => s.readBytes (sig + N64 + (208 * k).toUInt64) 208
  have hT : ∀ k, (0 : UInt64).toNat ≤ k → k < 14 → s8.readBytes (sig + N64 + (208 * k).toUInt64) 208 = T k := by
    intro k _ hk
    have hkN : (sig + N64 + (208 * k).toUInt64).toNat = sig.toNat + 16 + 208 * k := by
      rw [UInt64.toNat_add, hsigFN]; simp [Nat.toUInt64]; omega
    exact c18.readBytes_outside (by omega) (by rw [hkN]; unfold SCRATCH; omega)
  obtain ⟨s9, h9, hv9, ⟨w2, w3, hP9⟩, c9⟩ := forsRoots_spec hS hal (sigF := sig + N64) (by rw [hsigFN]; omega)
    (by rw [hsigFN]; unfold SCRATCH at *; omega) F D T 14 0 s8 0 0 rfl hP8 hDg hT
  -- the FORS public key (Algorithm 17, lines 21 to 24) into `node`
  obtain ⟨s10, h10, hP10, c10⟩ := setTypeAndClear_spec hS hP9 .forsRoots
  obtain ⟨s11, h11, hP11, c11⟩ := setKeyPairAddress_spec hS hP10 idxLeaf
  obtain ⟨s12, h12, hv12, hP12, c12'⟩ := tweak1_at hS hal hP11 (o := Scratch.node)
    ⟨by decide, by decide, Or.inl (by decide)⟩ (S + Scratch.ends) ROOTS_BYTES
    (by rw [scratch_add_toNat hS (o := Scratch.ends) (by decide), show Scratch.ends.toNat = 360 from rfl,
        show ROOTS_BYTES.toNat = 224 from rfl]; omega)
    (by rw [scratch_add_toNat hS (o := Scratch.ends) (by decide), show Scratch.ends.toNat = 360 from rfl]; omega)
  -- the hypertree (Algorithm 13) on top of it
  have hsigHN : (sig + HT_OFFSET).toNat = sig.toNat + 2928 := by
    rw [UInt64.toNat_add, show HT_OFFSET.toNat = 2928 from rfl, Nat.mod_eq_of_lt (by omega)]
  let Sigs : Nat → Bytes := fun j => s.readBytes (sig + HT_OFFSET + (704 * j).toUInt64) 704
  have c112 := (c9.trans c10).trans (c11.trans c12')
  have hSigs : ∀ k, (0 : UInt64).toNat ≤ k → k < 7 →
      s12.readBytes (sig + HT_OFFSET + (704 * k).toUInt64) 704 = Sigs k := by
    intro k _ hk
    have hkN : (sig + HT_OFFSET + (704 * k).toUInt64).toNat = sig.toNat + 2928 + 704 * k := by
      rw [UInt64.toNat_add, hsigHN]; simp [Nat.toUInt64]; omega
    exact (c18.trans c112).readBytes_outside (by omega) (by rw [hkN]; unfold SCRATCH; omega)
  obtain ⟨s13, h13, hv13, _, c13⟩ := htLayers_spec hS hal (sigHt := sig + HT_OFFSET) (idxTree := idxTree)
    (idxLeaf := idxLeaf) (by rw [hsigHN]; omega) (by rw [hsigHN]; unfold SCRATCH at *; omega)
    Sigs 7 0 s12 _ rfl hP12 hSigs
  -- the comparison with `PK.root`
  have hroot : s13.readBytes (pk + N64) 16 = s.readBytes (pk + 16) 16 :=
    ((c18.trans c112).trans c13).readBytes_outside (by rw [UInt64.toNat_add]; simp [N64]; omega)
      (by rw [UInt64.toNat_add]; simp [N64]; unfold SCRATCH; omega)
  have hrun : verify S pk ctx msg msgLen sig s =
      if decide (s13.readBytes (S + Scratch.node) 16 = s13.readBytes (pk + N64) 16) then .ok () s13
      else .err SlhDsaError.invalidSignature.err s13 := by
    have h4' : setSlice S 0 (S + Scratch.«prefix») Scratch.prefix_LEN s3 = .ok () s4 := h4
    have h6' : setTreeAddress S (t &&& ((1 <<< TREE_BITS) - 1)) s5 = .ok () s6 := h6
    have h8' : setKeyPairAddress S (u &&& ((1 <<< HP64) - 1)) s7 = .ok () s8 := h8
    have h11' : setKeyPairAddress S (u &&& ((1 <<< HP64) - 1)) s10 = .ok () s11 := h11
    have h13' : htLayers S (sig + HT_OFFSET) (t &&& ((1 <<< TREE_BITS) - 1)) (u &&& ((1 <<< HP64) - 1)) 0 s12 =
        .ok () s13 := h13
    simp only [SlhDsaProgram.verify, Bind.bind, SolanaM.bind, h1, h2, h3, ht, hu, h4', h5, h6', h7, h8', h9,
      h10, h11', h12, h13', eq16_run, SolanaM.require]
    split <;> rfl
  refine ⟨s13, ?_⟩
  rw [hrun]
  have hL : (s.readBytes (ctx + 1) (s.readU8 ctx).toNat).length = (s.readU8 ctx).toNat := readBytes_length _ _ _
  have hctxlt : ¬ (s.readBytes (ctx + 1) (s.readU8 ctx).toNat).length > 255 := by
    rw [hL]; have := (s.readU8 ctx).toNat_lt; omega
  simp only [SlhDsa.verify, verifyInternal, ite_false, readBytes_length,
    show SHA2_128s.sigBytes = 7856 from rfl, show SHA2_128s.pkBytes = 32 from rfl, ne_eq,
    not_true_eq_false, or_self, show SHA2_128s.n = 16 from rfl, show SHA2_128s.k = 14 from rfl,
    show SHA2_128s.a = 12 from rfl, show SHA2_128s.h = 63 from rfl, show SHA2_128s.hp = 9 from rfl]
  -- the digest: the specification's `H_msg` is the program's, truncated to `m = 30` bytes
  have hb1 : toByte (s.readU8 ctx).toNat 1 = [s.readU8 ctx] := by simp [toByte, Nat.toUInt8]
  have hctxFull : s.readBytes ctx (1 + (s.readU8 ctx).toNat) =
      [s.readU8 ctx] ++ s.readBytes (ctx + 1) (s.readU8 ctx).toNat := by
    rw [readBytes_add]; rfl
  have hHM : SlhDsa.hMsg SHA2_128s (List.take 16 (s.readBytes sig 7856)) (List.take 16 (s.readBytes pk 32))
      (List.drop 16 (s.readBytes pk 32))
      (toByte 0 1 ++ toByte (s.readU8 ctx).toNat 1 ++ s.readBytes (ctx + 1) (s.readU8 ctx).toNat ++
        s.readBytes msg msgLen.toNat) = D.take 30 := by
    rw [hMsg_eq, ← hD, ← readBytes_take s sig (show 16 ≤ 7856 by decide), hctxFull, hb1,
      show toByte 0 1 = [0] from rfl]
    conv => rhs; rw [← List.take_append_drop 16 (s.readBytes pk 32)]
    simp only [List.append_assoc, List.take_append_drop]
  have hctx255 : ¬ (s.readU8 ctx).toNat > 255 := by have := (s.readU8 ctx).toNat_lt; omega
  simp only [hHM, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceSub, List.take_take,
    List.drop_take, hctx255, ite_false, show min 21 30 = 21 from rfl, show min 7 9 = 7 from rfl,
    show min 2 2 = 2 from rfl, show 30 - 21 = 9 from rfl, show 30 - 28 = 2 from rfl]
  -- the indices and the FORS address, as the program computed them
  rw [← hidxTree, ← hidxLeaf]
  have hFeq : ({ tree := idxTree.toNat, type := FORS_TREE, keypair := idxLeaf.toNat } : Adrs) = F := rfl
  rw [hFeq]
  -- the FORS public key is what `node` held before the hypertree
  have hseedEq : List.take 16 (s.readBytes pk 32) = seed := (readBytes_take s pk (by decide)).symm
  have hfors : forsPkFromSig SHA2_128s (List.take 2912 (List.drop 16 (s.readBytes sig 7856))) (List.take 21 D)
      seed F = s12.readBytes (S + 136) 16 := by
    have hends : s11.readBytes (S + Scratch.ends) 224 = s9.readBytes (S + Scratch.ends) 224 :=
      (c10.trans c11).readBytes_off hS (o := Scratch.ends) (by decide) (fun k h1 h2 hk => by
        simp [Scratch.ends] at h1 h2; omega)
    rw [show S + 136 = S + Scratch.node from rfl, hv12, show ROOTS_BYTES.toNat = 224 from rfl, hends,
      show S + Scratch.ends = S + (360 + 16 * (0 : UInt64).toNat).toUInt64 from rfl,
      show (224 : Nat) = 16 * 14 from rfl, hv9]
    simp only [forsPkFromSig, show SHA2_128s.n = 16 from rfl, show SHA2_128s.a = 12 from rfl,
      show SHA2_128s.k = 14 from rfl]
    rw [readBytes_drop s sig (show 16 ≤ 7856 by decide), ← readBytes_take s _ (show 2912 ≤ 7856 - 16 by decide),
      show (12 + 1) * 16 = 208 from rfl, show (2912 : Nat) = 208 * 14 from rfl,
      chunks_readBytes s _ 208 14 (by decide), zipIdx_map_range, List.map_map, List.range_eq_range']
    rfl
  -- the hypertree
  rw [readBytes_drop s sig (show 2928 ≤ 7856 by decide), show 7856 - 2928 = 4928 from rfl, hseedEq,
    htVerify_eq, hfors, readBytes_drop s pk (show 16 ≤ 32 by decide), show 32 - 16 = 16 from rfl]
  have hnode : s13.readBytes (S + Scratch.node) 16 =
      htLoop seed (fun j => s.readBytes (sig + (2928 : Nat).toUInt64 + (704 * j).toUInt64) 704)
        idxTree.toNat idxLeaf.toNat 0 7 (s12.readBytes (S + 136) 16) := hv13
  rw [hnode, hroot]
  simp only [beq_iff_eq, decide_eq_true_eq]
  rfl

/-! ### The instruction -/

/-- Moving the stack pointer leaves memory as it was. -/
theorem readBytes_stackSp (s : SvmState) (x p : UInt64) (n : Nat) :
    ({ s with stackSp := x } : SvmState).readBytes p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [SvmState.readBytes, ih]; rfl

/-- A signature of the wrong length is invalid (Algorithm 20, lines 1 to 3). -/
theorem verify_wrong_length (M SIG ctx PK : Bytes) (h : SIG.length ≠ 7856) :
    SlhDsa.verify SHA2_128s M SIG ctx PK = false := by
  simp only [SlhDsa.verify, verifyInternal, show SHA2_128s.sigBytes = 7856 from rfl, ne_eq, h,
    not_false_eq_true, true_or, ite_true]
  split <;> rfl

/-- The `Verify` instruction: for a buffer the program accepts and well-formed instruction data
`[PK][|ctx|][ctx][signature length][message length]`, it succeeds exactly when FIPS 205's
`slh_verify` accepts the public key, context, signature and message, and fails with
`invalidSignature` otherwise. The scratch is the stack frame `stackAlloc` returns; it must not
overlap the instruction data or the buffer, which hold in Solana's memory map (the stack, the
input region and the account data are separate regions). -/
theorem processVerify_spec (s : SvmState) (buffer programId : UInt64) (args P : LeanSVM.ByteSlice)
    (hp : UploadBuffer.payload buffer programId BUFFER_MAGIC s = .ok P s)
    (L : UInt64) (hL : L = (s.readU8 (args.ptr + PK64)).toUInt64)
    (sigLen msgLen : UInt64) (hsigLen : sigLen = (s.readU16 (args.ptr + PK64 + 1 + L)).toUInt64)
    (hmsgLen : msgLen = (s.readU32 (args.ptr + PK64 + 1 + L + 2)).toUInt64)
    (hargs1 : PK64 + 1 ≤ args.len) (hargs2 : args.len = PK64 + 1 + L + 6)
    (hfit : sigLen + msgLen ≤ P.len)
    (hsp : 920 ≤ s.stackSp.toNat) (hspal : s.stackSp.toNat % 8 = 0)
    (hpk : Outside (s.stackSp - Scratch.SIZE) args.ptr 32)
    (hctx : Outside (s.stackSp - Scratch.SIZE) (args.ptr + PK64) (1 + L.toNat))
    (hmsg : sigLen = SIG64 → Outside (s.stackSp - Scratch.SIZE) (P.ptr + SIG64) msgLen.toNat)
    (hsig : sigLen = SIG64 → Outside (s.stackSp - Scratch.SIZE) P.ptr 7856) :
    ∃ s', processVerify buffer programId args s =
      if SlhDsa.verify SHA2_128s (s.readBytes (P.ptr + SIG64) msgLen.toNat)
          (s.readBytes P.ptr sigLen.toNat) (s.readBytes (args.ptr + PK64 + 1) L.toNat)
          (s.readBytes args.ptr 32)
      then .ok () s' else .err SlhDsaError.invalidSignature.err s' := by
  have r1 : (args.len >= PK64 + 1) = true := by simpa using hargs1
  have r2 : (args.len == PK64 + 1 + L + 6) = true := by simpa using hargs2
  have r3 : (sigLen + msgLen <= P.len) = true := by simpa using hfit
  have eL : (s.readU8 (args.ptr + PK64)).toUInt64 = L := hL.symm
  have esig : (s.readU16 (args.ptr + PK64 + 1 + L)).toUInt64 = sigLen := hsigLen.symm
  have emsg : (s.readU32 (args.ptr + PK64 + 1 + L + 2)).toUInt64 = msgLen := hmsgLen.symm
  by_cases hs : sigLen = SIG64
  · -- the right length: the stack frame, then `verify`
    let S := s.stackSp - Scratch.SIZE
    have hSN : S.toNat = s.stackSp.toNat - 920 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp [Scratch.SIZE]; omega))
    let sA : SvmState := { s with stackSp := S }
    have hS : S.toNat + SCRATCH < 2 ^ 64 := by
      unfold SCRATCH; rw [hSN]; have := s.stackSp.toNat_lt; omega
    have hal : S.toNat % 8 = 0 := by rw [hSN]; omega
    obtain ⟨s', hv⟩ := verify_spec hS hal sA args.ptr (args.ptr + PK64) (P.ptr + SIG64) msgLen P.ptr
      hpk (by show Outside S _ (1 + (s.readU8 _).toNat); rw [← eL] at hctx; simpa using hctx)
      (hmsg hs) (hsig hs)
    refine ⟨s', ?_⟩
    have hstack : stackAlloc Scratch.SIZE s = .ok S sA := by
      simp only [stackAlloc, rawStackAlloc]; rfl
    have r3' : decide (SIG64 + msgLen ≤ P.len) = true := by rw [← hs]; simpa using hfit
    simp only [processVerify, Bind.bind, SolanaM.bind, hp, SolanaM.require, r1,
      SolanaM.pure, loadU8, rawLoadU8, loadU16, rawLoadU16, loadU32, rawLoadU32, UInt64.add_zero,
      eL, r2, esig, emsg, hs, beq_self_eq_true, r3', decide_true, ↓reduceIte, hstack]
    rw [hv, show SIG64.toNat = 7856 from rfl]
    simp only [sA, readBytes_stackSp]
    rw [show (({ s with stackSp := S } : SvmState).readU8 (args.ptr + PK64)) = s.readU8 (args.ptr + PK64) from rfl,
      hL]
    simp
  · -- the wrong length: invalid, as in Algorithm 20
    refine ⟨s, ?_⟩
    have r4 : (sigLen == SIG64) = false := by simpa using hs
    have hspec : SlhDsa.verify SHA2_128s (s.readBytes (P.ptr + SIG64) msgLen.toNat)
        (s.readBytes P.ptr sigLen.toNat) (s.readBytes (args.ptr + PK64 + 1) L.toNat)
        (s.readBytes args.ptr 32) = false := by
      apply verify_wrong_length
      rw [readBytes_length]
      intro h; exact hs (UInt64.toNat_inj.mp (by rw [h]; rfl))
    rw [hspec]
    simp only [processVerify, Bind.bind, SolanaM.bind, hp, SolanaM.require, r1,
      SolanaM.pure, loadU8, rawLoadU8, loadU16, rawLoadU16, loadU32, rawLoadU32, UInt64.add_zero,
      eL, r2, esig, emsg, r3, r4, decide_true, ↓reduceIte, Bool.false_eq_true, SolanaM.fail]

/-! ### Axioms

Both theorems rest on Lean's three standard axioms and nothing else: no `sorry`, no
`native_decide`, no `bv_decide`. -/

/-- info: 'SlhDsaProof.verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_spec

/-- info: 'SlhDsaProof.processVerify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms processVerify_spec

end SlhDsaProof
