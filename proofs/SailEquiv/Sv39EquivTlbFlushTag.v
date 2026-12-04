From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge Sv39EquivTlbHit.

Open Scope Z_scope.

(** On a canonical Sv39 address, the address-selective flush uses the same
    sign-extended VPN as a lookup. The sign bit is VA[38], or VPN[26]. *)
Lemma sail_sv39_flush_canonical_vpn (va : vaddr) :
  sv39_va_canonical va = true ->
  @subrange_vec_dec 64 va 58 12 = @Sail.sign_extend' 27 47 (va_vpn va).
Proof.
  intro Hcanonical.
  unfold subrange_vec_dec. rewrite autocast_refl.
  unfold to_word_idx, MachineWord.slice. rewrite MachineWord.cast_idx_refl.
  change (bv_extract 12 47 va = bv_sign_extend 47 (bv_extract 12 27 va)).
  apply bv_eq, Z.bits_inj_iff'. intros i Hi.
  destruct (Z_lt_ge_dec i 47) as [Hinside | Habove].
  2: now rewrite !bv_unsigned_spec_high by (change (47 <= i); lia).
  rewrite bv_extract_unsigned, bv_sign_extend_unsigned.
  rewrite !bv_wrap_spec_low by (change (0 <= i < 47); lia).
  rewrite Z.shiftr_spec by lia.
  rewrite bv_extract_signed, bv_swrap_spec by lia.
  change (Z.of_N 27 - 1) with 26.
  destruct (Z_lt_ge_dec i 26) as [Hlow | Hhigh].
  - rewrite bool_decide_eq_true_2 by exact Hlow.
    now rewrite Z.shiftr_spec by lia.
  - rewrite bool_decide_eq_false_2 by lia.
    rewrite Z.shiftr_spec by lia.
    destruct (Z.eq_dec i 26) as [-> | Hnot_sign]; [reflexivity |].
    assert (Htop : Z.testbit (bv_unsigned (bv_extract 39 25 va)) (i - 27) =
                   Z.testbit (bv_unsigned va) (i + 12)).
    { rewrite bv_extract_unsigned.
      rewrite bv_wrap_spec_low by (change (0 <= i - 27 < 25); lia).
      rewrite Z.shiftr_spec by lia.
      change (Z.testbit (bv_unsigned va) (i - 27 + 39) =
              Z.testbit (bv_unsigned va) (i + 12)).
      f_equal. lia. }
    change (Z.testbit (bv_unsigned va) (i + 12) = bv_bit va 38).
    rewrite <- Htop.
    unfold sv39_va_canonical in Hcanonical.
    destruct (bv_bit va 38); apply bool_decide_eq_true in Hcanonical.
    + change (bv_unsigned (bv_extract 39 25 va) = Z.ones 25) in Hcanonical.
      rewrite Hcanonical. apply Z.ones_spec_low. lia.
    + rewrite Hcanonical. apply Z.testbit_0_l.
Qed.

(** The ASID part deliberately uses the Sail slot's G bit. The lookup at
    the entry's own ASID isolates the virtual-page comparison, including the
    page-size mask for 2 MiB and 1 GiB entries. *)
Lemma sail_sv39_flush_va_matches e sent asid va :
  R_sv39_tlb_entry e sent ->
  sv39_va_canonical va = true ->
  Sail.flush_TLB_Entry sent asid None (Some va) ST.S_Stage =
  ((match asid with
    | None => true
    | Some a => bool_decide (tlb_asid e = a) && negb (ST.TLB_Entry_global sent)
    end) && tlb_entry_matches_va e (tlb_asid e) va)%bool.
Proof.
  intros Hentry Hcanonical.
  pose proof (sail_sv39_tlb_match_agrees e sent (tlb_asid e) (Sail.zeros' 14) va Hentry
    (or_intror eq_refl)) as Hown.
  assert (Hex : @Sail.sign_extend' 64 64 va = va).
  { change (bv_sign_extend 64 va = va). apply bv_sign_extend_idemp. }
  assert (Htest : forall a, @eq_vec 16 (tlb_asid e) a = bool_decide (tlb_asid e = a)).
  { intro a. apply Bool.eq_true_iff_eq. now rewrite eq_vec_true_iff, bool_decide_eq_true. }
  assert (Hown_test : bool_decide (tlb_asid e = tlb_asid e) = true) by now apply bool_decide_eq_true.
  rewrite <- Hown.
  unfold Sail.flush_TLB_Entry, Sail.match_TLB_Entry. cbn beta iota zeta.
  change Sail.pagesize_bits with 12.
  rewrite Hex, (sail_sv39_flush_canonical_vpn va Hcanonical), (sv39_tlb_asid _ _ Hentry).
  destruct asid as [a |]; cbn beta iota zeta;
    rewrite !Htest, Hown_test; now rewrite Bool.orb_true_r.
Qed.
