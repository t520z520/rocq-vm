From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Sv39.
From RocqVMProofs.SailEquiv Require Import SailRun Sv39Equiv Sv39EquivPteRead
  Sv39EquivPtw Sv39EquivWalkRun Sv39EquivWalkBody Sv39EquivAddress Sv39EquivTlbFill.

Import ListNotations Sv39EquivPtw Sv39EquivWalkRun Sv39EquivAddress.
Open Scope Z_scope.

Definition sv39_tlb_vpn_offset (lvl : Sv39Level) : N :=
  match lvl with Lvl4K => 0 | Lvl2M => 9 | Lvl1G => 18 end%N.

Definition sv39_tlb_vpn_mask (width : N) (lvl : Sv39Level) : bv width :=
  Z_to_bv width (Z.ones (Z.of_N (sv39_tlb_vpn_offset lvl))).

Definition sv39_tlb_vpn_tag (lvl : Sv39Level) (vpn : bv 27) : bv 47 :=
  bv_and (bv_sign_extend 47 vpn) (bv_not (sv39_tlb_vpn_mask 47 lvl)).

Local Lemma sv39_word_eq_from_bits n (a b : bv n) :
  (forall i, 0 <= i < Z.of_N n ->
    Z.testbit (bv_unsigned a) i = Z.testbit (bv_unsigned b) i) ->
  a = b.
Proof.
  intro Hbits. apply bv_eq, Z.bits_inj_iff'. intros i Hi.
  destruct (Z_lt_ge_dec i (Z.of_N n)) as [Hlow | Hhigh].
  - apply Hbits. lia.
  - rewrite <- (bv_wrap_small n (bv_unsigned a)) by apply bv_unsigned_in_range.
    rewrite <- (bv_wrap_small n (bv_unsigned b)) by apply bv_unsigned_in_range.
    now rewrite !bv_wrap_spec_high by lia.
Qed.

Local Lemma sv39_vpn_offset_bound lvl : (sv39_tlb_vpn_offset lvl <= 26)%N.
Proof. destruct lvl; cbn; lia. Qed.

Local Lemma sv39_vpn_sign_extend_bit n (vpn : bv 27) i :
  0 <= i < Z.of_N n ->
  Z.testbit (bv_unsigned (bv_sign_extend n vpn)) i =
    Z.testbit (bv_unsigned vpn) (Z.min i 26).
Proof.
  intro Hi.
  rewrite bv_sign_extend_unsigned, bv_wrap_spec_low by exact Hi.
  unfold bv_signed. rewrite bv_swrap_spec by lia.
  change (Z.of_N 27 - 1) with 26.
  destruct (Z_lt_ge_dec i 26).
  - rewrite bool_decide_eq_true_2, Z.min_l by lia. reflexivity.
  - rewrite bool_decide_eq_false_2, Z.min_r by lia. reflexivity.
Qed.

Local Lemma sv39_vpn_mask_keep_bit n lvl (w : bv n) i :
  0 <= i < Z.of_N n ->
  Z.testbit (bv_unsigned (bv_and w (bv_not (sv39_tlb_vpn_mask n lvl)))) i =
    if Z.of_N (sv39_tlb_vpn_offset lvl) <=? i
    then Z.testbit (bv_unsigned w) i else false.
Proof.
  intro Hi.
  unfold sv39_tlb_vpn_mask.
  rewrite bv_and_unsigned, Z.land_spec, bv_not_unsigned, bv_wrap_spec_low by exact Hi.
  rewrite Z.lnot_spec, Z_to_bv_unsigned, bv_wrap_spec_low by lia.
  rewrite Z.testbit_ones by lia.
  replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
  destruct (Z.ltb_spec i (Z.of_N (sv39_tlb_vpn_offset lvl))).
  - rewrite (proj2 (Z.leb_gt (Z.of_N (sv39_tlb_vpn_offset lvl)) i) ltac:(lia)).
    now rewrite andb_false_r.
  - rewrite (proj2 (Z.leb_le (Z.of_N (sv39_tlb_vpn_offset lvl)) i) ltac:(lia)).
    now rewrite andb_true_r.
Qed.

Local Lemma sv39_vpn_tag_bit lvl vpn i :
  0 <= i < 47 ->
  Z.testbit (bv_unsigned (sv39_tlb_vpn_tag lvl vpn)) i =
    if Z.of_N (sv39_tlb_vpn_offset lvl) <=? i
    then Z.testbit (bv_unsigned vpn) (Z.min i 26) else false.
Proof.
  intro Hi. unfold sv39_tlb_vpn_tag.
  rewrite sv39_vpn_mask_keep_bit, sv39_vpn_sign_extend_bit by exact Hi.
  reflexivity.
Qed.

Lemma sv39_tlb_vpn_tag_from_fill lvl (vpn : bv 27) :
  @Sail.sign_extend' 27 47
    (@and_vec 27 vpn (@not_vec 27 (@Sail.zero_extend' (Z.of_N (sv39_tlb_vpn_offset lvl)) 27
      (Sail.ones (Z.of_N (sv39_tlb_vpn_offset lvl)))))) =
  sv39_tlb_vpn_tag lvl vpn.
Proof.
  replace (Sail.zero_extend' 27 (Sail.ones (Z.of_N (sv39_tlb_vpn_offset lvl))))
    with (sv39_tlb_vpn_mask 27 lvl) by (destruct lvl; reflexivity).
  change (bv_sign_extend 47 (bv_and vpn (bv_not (sv39_tlb_vpn_mask 27 lvl))) =
    sv39_tlb_vpn_tag lvl vpn).
  apply sv39_word_eq_from_bits. intros i Hi.
  change (0 <= i < 47) in Hi.
  rewrite sv39_vpn_sign_extend_bit by exact Hi.
  rewrite sv39_vpn_mask_keep_bit by (change (0 <= Z.min i 26 < 27); lia).
  rewrite sv39_vpn_tag_bit by exact Hi.
  pose proof (sv39_vpn_offset_bound lvl).
  destruct (Z_lt_ge_dec i 26).
  - now rewrite Z.min_l by lia.
  - assert (Hkeep : Z.of_N (sv39_tlb_vpn_offset lvl) <= 26) by lia.
    rewrite (proj2 (Z.leb_le (Z.of_N (sv39_tlb_vpn_offset lvl)) i) ltac:(lia)),
      Z.min_r by lia.
    now rewrite (proj2 (Z.leb_le (Z.of_N (sv39_tlb_vpn_offset lvl)) 26) Hkeep).
Qed.

Lemma sv39_tlb_vpn_tag_eq_iff lvl (a b : bv 27) :
  sv39_tlb_vpn_tag lvl a = sv39_tlb_vpn_tag lvl b <->
  bv_extract (sv39_tlb_vpn_offset lvl) (27 - sv39_tlb_vpn_offset lvl) a =
  bv_extract (sv39_tlb_vpn_offset lvl) (27 - sv39_tlb_vpn_offset lvl) b.
Proof.
  pose proof (sv39_vpn_offset_bound lvl) as Hoffset.
  set (low := sv39_tlb_vpn_offset lvl) in *.
  assert (Hwidth : Z.of_N (27 - low) = 27 - Z.of_N low)
    by (rewrite N2Z.inj_sub by lia; reflexivity).
  split.
  - intros Htag. apply sv39_word_eq_from_bits. intros i Hi.
    rewrite !bv_extract_unsigned, !bv_wrap_spec_low by exact Hi.
    rewrite !Z.shiftr_spec by lia.
    pose proof (f_equal (fun v : bv 47 => Z.testbit (bv_unsigned v) (i + Z.of_N low))
      Htag) as Hbit.
    cbn beta in Hbit. rewrite Hwidth in Hi.
    rewrite !sv39_vpn_tag_bit in Hbit by lia.
    fold low in Hbit.
    rewrite (proj2 (Z.leb_le (Z.of_N low) (i + Z.of_N low)) ltac:(lia)),
      !Z.min_l in Hbit by lia.
    exact Hbit.
  - intros Hhigh. apply sv39_word_eq_from_bits. intros i Hi.
    change (0 <= i < 47) in Hi. rewrite !sv39_vpn_tag_bit by exact Hi.
    fold low. destruct (Z.leb_spec0 (Z.of_N low) i) as [Hkeep | Hskip]; [|reflexivity].
    set (j := Z.min i 26 - Z.of_N low).
    assert (Hj : 0 <= j < Z.of_N (27 - low)) by (unfold j; rewrite Hwidth; lia).
    pose proof (f_equal (fun v : bv (27 - low) => Z.testbit (bv_unsigned v) j)
      Hhigh) as Hbit.
    cbn beta in Hbit.
    rewrite !bv_extract_unsigned, !bv_wrap_spec_low in Hbit by exact Hj.
    rewrite !Z.shiftr_spec in Hbit by lia.
    replace (j + Z.of_N low) with (Z.min i 26) in Hbit by (unfold j; lia).
    exact Hbit.
Qed.

(** The stage, ASID and VPN tag of a candidate lookup entry. The full
    cached entry relation also connects the effective global bit. *)
Record R_sv39_tlb_entry (e : TlbEntry) (sent : ST.TLB_Entry) : Prop := {
  sv39_tlb_stage : ST.TLB_Entry_stage sent = ST.S_Stage;
  sv39_tlb_asid : ST.TLB_Entry_asid sent = tlb_asid e;
  sv39_tlb_mask : ST.TLB_Entry_levelMask sent = sv39_tlb_vpn_mask 47 (tlb_level e);
  sv39_tlb_tag : ST.TLB_Entry_vpn sent = sv39_tlb_vpn_tag (tlb_level e) (tlb_vpn e)
}.

Local Lemma sv39_tlb_extract_full (v : bv 27) : bv_extract 0 27 v = v.
Proof.
  apply bv_eq. rewrite bv_extract_0_unsigned, bv_wrap_small
    by apply bv_unsigned_in_range. reflexivity.
Qed.

Theorem sail_sv39_tlb_match_agrees e sent asid vmid va :
  R_sv39_tlb_entry e sent ->
  (ST.TLB_Entry_global sent = tlb_global e \/ tlb_asid e = asid) ->
  Sail.match_TLB_Entry sent asid vmid (@Sail.sign_extend' 27 47 (va_vpn va)) ST.S_Stage =
  tlb_entry_matches_va e asid va.
Proof.
  intros [Hstage Hasid Hmask Htag] Hglobal.
  unfold Sail.match_TLB_Entry, tlb_entry_matches_va.
  rewrite Hstage, Hasid, Hmask, Htag.
  cbn beta iota zeta.
  change (((ST.TLB_Entry_global sent || @eq_vec 16 (tlb_asid e) asid) &&
    (@eq_vec 47 (sv39_tlb_vpn_tag (tlb_level e) (tlb_vpn e))
      (sv39_tlb_vpn_tag (tlb_level e) (va_vpn va)) && true))%bool =
    ((tlb_global e || bool_decide (tlb_asid e = asid)) &&
      match tlb_level e with
      | Lvl4K => bool_decide (tlb_vpn e = va_vpn va)
      | Lvl2M => bool_decide (bv_extract 9 18 (tlb_vpn e) = bv_extract 9 18 (va_vpn va))
      | Lvl1G => bool_decide (bv_extract 18 9 (tlb_vpn e) = bv_extract 18 9 (va_vpn va))
      end)%bool).
  rewrite andb_true_r.
  assert (Hasid_test : @eq_vec 16 (tlb_asid e) asid = bool_decide (tlb_asid e = asid)).
  { apply Bool.eq_true_iff_eq. now rewrite eq_vec_true_iff, bool_decide_eq_true. }
  assert (Hlookup_vpn :
    @eq_vec 47 (sv39_tlb_vpn_tag (tlb_level e) (tlb_vpn e))
      (sv39_tlb_vpn_tag (tlb_level e) (va_vpn va)) =
    match tlb_level e with
    | Lvl4K => bool_decide (tlb_vpn e = va_vpn va)
    | Lvl2M => bool_decide (bv_extract 9 18 (tlb_vpn e) = bv_extract 9 18 (va_vpn va))
    | Lvl1G => bool_decide (bv_extract 18 9 (tlb_vpn e) = bv_extract 18 9 (va_vpn va))
    end).
  { apply Bool.eq_true_iff_eq. rewrite eq_vec_true_iff, sv39_tlb_vpn_tag_eq_iff.
    destruct (tlb_level e); cbn [sv39_tlb_vpn_offset];
      rewrite bool_decide_eq_true; try reflexivity.
    now rewrite !sv39_tlb_extract_full. }
  rewrite Hasid_test, Hlookup_vpn.
  destruct Hglobal as [-> | Heq]; [reflexivity|].
  rewrite bool_decide_eq_true_2 by exact Heq. now rewrite !orb_true_r.
Qed.

Theorem sail_sv39_tlb_lookup_agrees base size s ram e sent asid vmid va slot_vpn :
  R_sv39_tlb_entry e sent ->
  (ST.TLB_Entry_global sent = tlb_global e \/ tlb_asid e = asid) ->
  vec_access_dec (ST.register_lookup (ST.R_vector_64_option_TLB_Entry ST.tlb) s)
    (Sail.tlb_hash 39 slot_vpn ST.S_Stage) = Some sent ->
  Sail.tlb_hash 39 slot_vpn ST.S_Stage = Sail.tlb_hash 39 (va_vpn va) ST.S_Stage ->
  tlb_entry_matches_va e asid va = true ->
  exists tr, sail_run (registers_and_pte_reads base size)
    (Sail.lookup_TLB 39 asid vmid (va_vpn va) ST.S_Stage)
    (s, ram) (Some (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage, sent)) (s, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intros Hentry Hglobal Hslot Hindex Hmatch.
  pose proof (sail_sv39_tlb_match_agrees e sent asid vmid va Hentry Hglobal) as Htest.
  rewrite Hmatch in Htest. rewrite Hindex in Hslot.
  unfold Sail.lookup_TLB. eexists. split.
  - eapply SailRunNext; [reflexivity|]. cbn beta zeta.
    lazymatch goal with
    | |- context [vec_access_dec ?entries ?index] =>
      assert (Hselected : vec_access_dec entries index = Some sent) by exact Hslot;
      rewrite Hselected
    end.
    lazymatch goal with
    | |- context [Sail.match_TLB_Entry ?entry ?aid ?mid ?vpn ?stage] =>
      assert (Hselected_match : Sail.match_TLB_Entry entry aid mid vpn stage = true)
        by exact Htest;
      rewrite Hselected_match
    end.
    constructor.
  - reflexivity.
Qed.

Definition sv39_tlb_entry_template (lvl : Sv39Level) (pte : word64) : ST.TLB_Entry :=
  match lvl with
  | Lvl1G => tlb_entry_1G pte
  | Lvl2M => tlb_entry_2M pte
  | Lvl4K => tlb_entry_4K pte
  end.

Record R_sv39_tlb_hit_entry (e : TlbEntry) (sent : ST.TLB_Entry) : Prop := {
  sv39_tlb_hit_lookup : R_sv39_tlb_entry e sent;
  sv39_tlb_hit_pte : ST.TLB_Entry_pte sent = tlb_pte e;
  sv39_tlb_hit_ppn : ST.TLB_Entry_ppn sent =
    ST.TLB_Entry_ppn (sv39_tlb_entry_template (tlb_level e) (tlb_pte e));
  sv39_tlb_hit_pbmt : ST.TLB_Entry_pbmt sent = ST.PBMT_PMA;
  sv39_tlb_hit_global : ST.TLB_Entry_global sent = tlb_global e
}.

Theorem sail_sv39_tlb_hit_paddr_agrees e sent va :
  R_sv39_tlb_hit_entry e sent ->
  sail_final_paddr (Sail.tlb_get_ppn 39 sent (va_vpn va)) va =
  pte_compose_paddr (tlb_level e) (tlb_pte e) va.
Proof.
  intros [[_ _ Hmask _] _ Hppn _ _].
  assert (Htemplate_mask : ST.TLB_Entry_levelMask
    (sv39_tlb_entry_template (tlb_level e) (tlb_pte e)) = sv39_tlb_vpn_mask 47 (tlb_level e)).
  { destruct (tlb_level e); reflexivity. }
  unfold Sail.tlb_get_ppn at 1.
  rewrite Hppn, Hmask, <- Htemplate_mask.
  apply sail_final_paddr_eq.
Qed.

Lemma sail_sv39_filled_lookup_entry asid vmid vpn ppn pte pte_addr pbmt lvl global :
  R_sv39_tlb_entry (BuildTlbEntry asid vpn lvl pte global)
    (sail_sv39_tlb_fill_entry asid vmid vpn ppn pte pte_addr pbmt
      (Z.of_nat (sv39_level_nat lvl)) global).
Proof.
  constructor.
  - reflexivity.
  - reflexivity.
  - destruct lvl; reflexivity.
  - destruct lvl.
    + exact (sv39_tlb_vpn_tag_from_fill Lvl1G vpn).
    + exact (sv39_tlb_vpn_tag_from_fill Lvl2M vpn).
    + exact (sv39_tlb_vpn_tag_from_fill Lvl4K vpn).
Qed.

Lemma sail_sv39_filled_hit_entry asid vmid vpn ppn pte pte_addr lvl global :
  ST.TLB_Entry_ppn (sail_sv39_tlb_fill_entry asid vmid vpn ppn pte pte_addr ST.PBMT_PMA
    (Z.of_nat (sv39_level_nat lvl)) global) =
  ST.TLB_Entry_ppn (sv39_tlb_entry_template lvl pte) ->
  R_sv39_tlb_hit_entry (BuildTlbEntry asid vpn lvl pte global)
    (sail_sv39_tlb_fill_entry asid vmid vpn ppn pte pte_addr ST.PBMT_PMA
      (Z.of_nat (sv39_level_nat lvl)) global).
Proof.
  intro Hppn. constructor.
  - apply sail_sv39_filled_lookup_entry.
  - change (bv_zero_extend 64 pte = pte). apply bv_zero_extend_idemp.
  - exact Hppn.
  - reflexivity.
  - reflexivity.
Qed.

(** The selected entry is the installed one when lookup and fill use
    the same hash. This can hold for distinct VPNs inside a superpage. *)
Theorem sail_sv39_tlb_lookup_after_fill base size s ram asid vmid fill_vpn ppn pte
    pte_addr pbmt lvl global va :
  Sail.tlb_hash 39 fill_vpn ST.S_Stage = Sail.tlb_hash 39 (va_vpn va) ST.S_Stage ->
  tlb_entry_matches_va (BuildTlbEntry asid fill_vpn lvl pte global) asid va = true ->
  let level := Z.of_nat (sv39_level_nat lvl) in
  let filled := sail_sv39_tlb_fill_regs s asid vmid fill_vpn ppn pte pte_addr pbmt level global in
  let ent := sail_sv39_tlb_fill_entry asid vmid fill_vpn ppn pte pte_addr pbmt level global in
  exists tr, sail_run (registers_and_pte_reads base size)
    (Sail.lookup_TLB 39 asid vmid (va_vpn va) ST.S_Stage)
    (filled, ram) (Some (Sail.tlb_hash 39 (va_vpn va) ST.S_Stage, ent)) (filled, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  intros Hhash Hmatch level filled ent.
  eapply sail_sv39_tlb_lookup_agrees with
    (e := BuildTlbEntry asid fill_vpn lvl pte global) (slot_vpn := fill_vpn).
  - apply sail_sv39_filled_lookup_entry.
  - right. reflexivity.
  - unfold filled. rewrite sail_sv39_tlb_fill_slots by apply sv39_tlb_hash_bounds.
    destruct (Z.eq_dec (Sail.tlb_hash 39 fill_vpn ST.S_Stage)
      (Sail.tlb_hash 39 fill_vpn ST.S_Stage)); [reflexivity | contradiction].
  - exact Hhash.
  - exact Hmatch.
Qed.

Lemma sail_sv39_filled_walk_hit_entry asid vmid va pte pte_addr lvl global :
  R_sv39_tlb_hit_entry (BuildTlbEntry asid (va_vpn va) lvl pte global)
    (sail_sv39_tlb_fill_entry asid vmid (va_vpn va)
      (sail_sv39_leaf_ppn (sv39_level_nat lvl) va pte) pte pte_addr ST.PBMT_PMA
      (Z.of_nat (sv39_level_nat lvl)) global).
Proof.
  apply sail_sv39_filled_hit_entry.
  rewrite sail_sv39_tlb_fill_walk_ppn.
  destruct lvl; cbn [sv39_tlb_entry_template sv39_level_nat];
    rewrite ?tlb_entry_1G_ppn, ?tlb_entry_2M_ppn, ?tlb_entry_4K_ppn,
      Sv39Equiv.Sv39Equiv.sail_PPN_eq;
    symmetry; apply bv_zero_extend_idemp.
Qed.
