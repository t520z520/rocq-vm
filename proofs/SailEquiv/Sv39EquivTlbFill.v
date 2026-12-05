From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  Bitfield Sv39Equiv Sv39EquivPteRead Sv39EquivPtw Sv39EquivWalkRun Sv39EquivWalkBody.

Import ListNotations Sv39Equiv Sv39EquivPtw Sv39EquivWalkRun Sv39EquivWalkBody.
Open Scope Z_scope.

(** The S-stage Sv39 TLB fill stores the full PTE and ASID. Sail masks
    the low VPN and PPN bits of superpage entries and uses the original
    VPN to select one direct-mapped slot. *)
Definition sail_sv39_tlb_fill_entry (asid : mword 16) (vmid : mword 14)
    (vpn : mword 27) (ppn : mword 44) (pte : word64) (pte_addr : ST.physaddr)
    (pbmt : ST.page_based_mem_type) (level : Z) (global : bool) : ST.TLB_Entry :=
  let mask := Sail.ones (level * 9) in
  {| ST.TLB_Entry_asid := asid;
     ST.TLB_Entry_vmid := vmid;
     ST.TLB_Entry_stage := ST.S_Stage;
     ST.TLB_Entry_global := global;
     ST.TLB_Entry_pte := @Sail.zero_extend' 64 64 pte;
     ST.TLB_Entry_pteAddr := pte_addr;
     ST.TLB_Entry_pbmt := pbmt;
     ST.TLB_Entry_levelMask := @Sail.zero_extend' (level * 9) 47 mask;
     ST.TLB_Entry_vpn := @Sail.sign_extend' 27 47
       (@and_vec 27 vpn (@not_vec 27 (@Sail.zero_extend' (level * 9) 27 mask)));
     ST.TLB_Entry_ppn := @Sail.zero_extend' 44 44
       (@and_vec 44 ppn (@not_vec 44 (@Sail.zero_extend' (level * 9) 44 mask))) |}.

Local Definition sail_tlb_reg := ST.R_vector_64_option_TLB_Entry ST.tlb.

Definition sail_sv39_tlb_fill_regs s asid vmid vpn ppn pte pte_addr pbmt level global : ST.regstate :=
  let entry := sail_sv39_tlb_fill_entry asid vmid vpn ppn pte pte_addr pbmt level global in
  ST.register_set sail_tlb_reg
    (vec_update_dec (ST.register_lookup sail_tlb_reg s)
      (Sail.tlb_hash 39 vpn ST.S_Stage) (Some entry)) s.

Theorem sail_sv39_add_to_tlb_run base size s ram (asid : mword 16) (vmid : mword 14)
    (vpn : mword 27) (ppn : mword 44) (pte : word64) (pte_addr : ST.physaddr)
    (pbmt : ST.page_based_mem_type) (level : Z) (global : bool) :
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.add_to_TLB 39 asid vmid vpn ppn pte pte_addr pbmt level global ST.S_Stage)
      (s, ram) tt (sail_sv39_tlb_fill_regs s asid vmid vpn ppn pte pte_addr pbmt level global, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  unfold Sail.add_to_TLB, sail_sv39_tlb_fill_regs.
  eexists. split.
  - eapply SailRunNext; [reflexivity |].
    eapply SailRunNext; [reflexivity |].
    eapply SailRunNext; [reflexivity |].
    constructor.
  - reflexivity.
Qed.

Theorem sail_sv39_tlb_fill_other_register s asid vmid vpn ppn pte pte_addr pbmt level global r :
  ST.register_beq r sail_tlb_reg = false ->
  ST.register_lookup r (sail_sv39_tlb_fill_regs s asid vmid vpn ppn pte pte_addr pbmt level global) =
  ST.register_lookup r s.
Proof. unfold sail_sv39_tlb_fill_regs. apply ST.irrelevant_register_set. Qed.

Lemma sv39_tlb_hash_bounds (vpn : mword 27) :
  0 <= Sail.tlb_hash 39 vpn ST.S_Stage < 64.
Proof.
  unfold Sail.tlb_hash, Operators_mwords.uint, MachineWord.MachineWord.word_to_N.
  rewrite Z2N.id by apply bv_unsigned_in_range.
  apply (bv_unsigned_in_range 6).
Qed.

Local Lemma nth_list_update {A} (xs : list A) (i j : nat) (x default : A) :
  (i < length xs)%nat ->
  nth j (list_update xs i x) default = if Nat.eqb j i then x else nth j xs default.
Proof.
  revert xs j. induction i as [|i IH]; intros [|y ys] [|j] Hi;
    cbn [list_update firstn skipn nth app Nat.eqb length] in *; try lia; try reflexivity.
  apply IH. lia.
Qed.

Local Lemma vec_update_dec_contents {A} `{Inhabited A} n (slots : vec A n) i x :
  0 <= i < n ->
  projT1 (vec_update_dec slots i x) = update_list_dec (projT1 slots) i x.
Proof.
  intro Hi. unfold vec_update_dec.
  destruct (sumbool_of_bool (0 <=? i <? n)) as [Hvalid | Hbad]; [reflexivity |].
  assert (Hvalid : (0 <=? i <? n) = true) by (apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  congruence.
Qed.

Lemma sv39_vec_access_dec_update {A} `{Inhabited A} (slots : vec A 64) i j x :
  0 <= i < 64 -> 0 <= j < 64 ->
  vec_access_dec (vec_update_dec slots i x) j =
  if Z.eq_dec j i then x else vec_access_dec slots j.
Proof.
  intros Hi Hj.
  pose proof (vec_update_dec_contents 64 slots i x Hi) as Hcontents.
  pose proof (projT2 (vec_update_dec slots i x)) as Hlen'.
  change (length (projT1 (vec_update_dec slots i x)) = 64%nat) in Hlen'.
  rewrite Hcontents in Hlen'.
  unfold vec_access_dec. rewrite Hcontents.
  destruct slots as [xs Hlen]. cbn [projT1] in Hlen' |- *.
  change (length xs = 64%nat) in Hlen.
  unfold access_list_dec, update_list_dec, access_list_inc, update_list_inc, length_list in *.
  rewrite Hlen', Hlen.
  change (Z.of_nat 64) with 64.
  assert (Hj' : (64 - 1 - j <? 0) = false) by (apply Z.ltb_ge; lia).
  rewrite Hj', nth_list_update by lia.
  destruct (Z.eq_dec j i) as [-> | Hneq].
  - now rewrite Nat.eqb_refl.
  - assert (Hneq_nat : Nat.eqb (Z.to_nat (64 - 1 - j)) (Z.to_nat (64 - 1 - i)) = false)
      by (apply Nat.eqb_neq; lia).
    now rewrite Hneq_nat.
Qed.

Theorem sail_sv39_tlb_fill_slots s asid vmid vpn ppn pte pte_addr pbmt level global slot :
  0 <= slot < 64 ->
  vec_access_dec (ST.register_lookup sail_tlb_reg
    (sail_sv39_tlb_fill_regs s asid vmid vpn ppn pte pte_addr pbmt level global)) slot =
  if Z.eq_dec slot (Sail.tlb_hash 39 vpn ST.S_Stage) then
    Some (sail_sv39_tlb_fill_entry asid vmid vpn ppn pte pte_addr pbmt level global)
  else vec_access_dec (ST.register_lookup sail_tlb_reg s) slot.
Proof.
  intro Hslot. unfold sail_sv39_tlb_fill_regs. rewrite ST.register_lookup_set.
  apply sv39_vec_access_dec_update; [apply sv39_tlb_hash_bounds | exact Hslot].
Qed.

(** The RocqVM entry retains the full virtual page number. Its level
    specifies exactly which low bits the Sail tag drops. The explicit
    Sail global flag also carries G from any traversed nonleaf PTE. *)
Theorem sail_sv39_tlb_fill_entry_matches asid vmid vpn ppn pte pte_addr pbmt lvl global :
  let bits := Z.of_nat (sv39_level_nat lvl) * 9 in
  let vm_entry := BuildTlbEntry asid vpn lvl pte global in
  let entry := sail_sv39_tlb_fill_entry asid vmid vpn ppn pte pte_addr pbmt
    (Z.of_nat (sv39_level_nat lvl)) global in
  ST.TLB_Entry_asid entry = tlb_asid vm_entry /\
  ST.TLB_Entry_pte entry = tlb_pte vm_entry /\
  ST.TLB_Entry_levelMask entry = Z_to_bv 47 (2 ^ bits - 1) /\
  ST.TLB_Entry_vpn entry = bv_sign_extend 47
    (bv_and (tlb_vpn vm_entry) (bv_not (Z_to_bv 27 (2 ^ bits - 1)))) /\
  ST.TLB_Entry_ppn entry = bv_and ppn (bv_not (Z_to_bv 44 (2 ^ bits - 1))).
Proof.
  cbv zeta. refine (conj eq_refl (conj _ (conj _ (conj _ _)))).
  - change (bv_zero_extend 64 pte = pte). apply bv_zero_extend_idemp.
  - destruct lvl; reflexivity.
  - destruct lvl; reflexivity.
  - destruct lvl; apply bv_zero_extend_idemp.
Qed.

Local Lemma sv39_mask_ppn_unsigned (ppn : bv 44) k :
  0 <= k <= 44 ->
  bv_unsigned (bv_and ppn (bv_not (Z_to_bv 44 (2 ^ k - 1)))) =
  Z.shiftl (Z.shiftr (bv_unsigned ppn) k) k.
Proof.
  intro Hk.
  assert (Hmask : 0 <= 2 ^ k - 1 < bv_modulus 44).
  { change (0 <= 2 ^ k - 1 < 2 ^ 44).
    pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)).
    pose proof (Z.pow_le_mono_r 2 k 44 ltac:(lia) ltac:(lia)). lia. }
  rewrite bv_and_unsigned, bv_not_unsigned, bv_wrap_land.
  rewrite Z_to_bv_unsigned, (bv_wrap_small 44 _ Hmask).
  rewrite (Z.land_comm (Z.lnot _)), Z.land_assoc.
  rewrite Z.land_ones by lia.
  rewrite Z.mod_small by apply (bv_unsigned_in_range 44).
  rewrite <- Z.ldiff_land.
  replace (2 ^ k - 1) with (Z.ones k) by (rewrite Z.ones_equiv; lia).
  now rewrite Z.ldiff_ones_r by lia.
Qed.

Local Lemma sv39_extract_high_unsigned n k (x : bv n) :
  (k <= n)%N ->
  bv_unsigned (bv_extract k (n - k) x) = Z.shiftr (bv_unsigned x) (Z.of_N k).
Proof.
  intro Hk. rewrite bv_extract_unsigned, bv_wrap_small; [reflexivity |].
  unfold bv_modulus. rewrite Z.shiftr_div_pow2 by lia.
  assert (Hpow : 0 < 2 ^ Z.of_N k) by (apply Z.pow_pos_nonneg; lia).
  split.
  - apply Z.div_pos; [apply (proj1 (bv_unsigned_in_range n x)) | exact Hpow].
  - apply Z.div_lt_upper_bound; [exact Hpow |].
    rewrite <- Z.pow_add_r by lia.
    replace (Z.of_N k + Z.of_N (n - k)) with (Z.of_N n) by (rewrite N2Z.inj_sub; lia).
    apply (proj2 (bv_unsigned_in_range n x)).
Qed.

Local Lemma sv39_mask_ppn_of_equivalent_high_bits k (x y : bv 44) :
  (k <= 44)%N ->
  bv_extract k (44 - k) x = bv_extract k (44 - k) y ->
  bv_and x (bv_not (Z_to_bv 44 (2 ^ Z.of_N k - 1))) =
  bv_and y (bv_not (Z_to_bv 44 (2 ^ Z.of_N k - 1))).
Proof.
  intros Hk Hhigh. apply bv_eq. rewrite !sv39_mask_ppn_unsigned by lia.
  apply (f_equal bv_unsigned) in Hhigh.
  rewrite !sv39_extract_high_unsigned in Hhigh by exact Hk. now rewrite Hhigh.
Qed.

Local Ltac normalize_tlb_ppn_concat :=
  unfold subrange_vec_dec, concat_vec;
  repeat rewrite autocast_refl;
  unfold to_word_idx;
  repeat rewrite MachineWord.cast_idx_refl;
  unfold MachineWord.slice, MachineWord.concat.

(** The fill removes the VPN bits inserted by the successful walker for
    a superpage and stores the masked original PTE page number. *)
Theorem sail_sv39_tlb_fill_walk_ppn asid vmid va pte pte_addr pbmt lvl global :
  let bits := Z.of_nat (sv39_level_nat lvl) * 9 in
  let ppn := sail_sv39_leaf_ppn (sv39_level_nat lvl) va pte in
  ST.TLB_Entry_ppn (sail_sv39_tlb_fill_entry asid vmid (va_vpn va) ppn pte pte_addr pbmt
    (Z.of_nat (sv39_level_nat lvl)) global) =
  bv_and (bv_extract 10 44 pte) (bv_not (Z_to_bv 44 (2 ^ bits - 1))).
Proof.
  cbv zeta.
  destruct (sail_sv39_tlb_fill_entry_matches asid vmid (va_vpn va)
    (sail_sv39_leaf_ppn (sv39_level_nat lvl) va pte) pte pte_addr pbmt lvl global)
    as (_ & _ & _ & _ & Hppn).
  rewrite Hppn. destruct lvl.
  - apply (sv39_mask_ppn_of_equivalent_high_bits 18); [lia |].
    cbn [sv39_level_nat sail_sv39_leaf_ppn]. rewrite sail_PPN_eq.
    normalize_tlb_ppn_concat.
    change (bv_extract 18 26 (bv_concat (26 + 18)%N
      (bv_extract 18 26 (bv_extract 10 44 pte)) (bv_extract 0 18 (va_vpn va))) =
      bv_extract 18 26 (bv_extract 10 44 pte)).
    rewrite (extract_concat_high 26 18 26). apply bv_eq.
    rewrite bv_extract_0_unsigned, bv_wrap_small by apply bv_unsigned_in_range. reflexivity.
  - apply (sv39_mask_ppn_of_equivalent_high_bits 9); [lia |].
    cbn [sv39_level_nat sail_sv39_leaf_ppn]. rewrite sail_PPN_eq.
    normalize_tlb_ppn_concat.
    change (bv_extract 9 35 (bv_concat (35 + 9)%N
      (bv_extract 9 35 (bv_extract 10 44 pte)) (bv_extract 0 9 (va_vpn va))) =
      bv_extract 9 35 (bv_extract 10 44 pte)).
    rewrite (extract_concat_high 35 9 35). apply bv_eq.
    rewrite bv_extract_0_unsigned, bv_wrap_small by apply bv_unsigned_in_range. reflexivity.
  - cbn [sv39_level_nat sail_sv39_leaf_ppn]. now rewrite sail_PPN_eq.
Qed.
