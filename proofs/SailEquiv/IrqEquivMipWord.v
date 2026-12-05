From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate
  IrqEquivSelect IrqEquivTimer IrqEquivTimerProfile IrqEquivUpdateFull
  IrqEquivPendingMask IrqEquivSourceMipBridge.

Open Scope Z_scope.

Local Definition platform_irq_bits : word64 := Z_to_bv 64 0xA02.

Local Lemma platform_flags_use_only_defined_irqs : six_irq_mask platform_irq_bits.
Proof.
  intros k H1 H3 H5 H7 H9 H11. unfold bv_bit.
  change (Z.testbit (Z.lor (2 ^ 11) (Z.lor (2 ^ 9) (2 ^ 1)))
    (Z.of_N k) = false).
  rewrite !Z.lor_spec, !Z.pow2_bits_false by lia. reflexivity.
Qed.

Local Lemma one_bit_choices (b : mword 1) :
  b = Z_to_bv 1 0 \/ b = Z_to_bv 1 1.
Proof.
  pose proof (bv_unsigned_in_range 1 b) as Hb.
  change (0 <= bv_unsigned b < 2) in Hb.
  assert (Hb01 : bv_unsigned b = 0 \/ bv_unsigned b = 1) by lia.
  destruct Hb01 as [Hb0 | Hb1]; [left | right]; apply bv_eq; assumption.
Qed.

Local Lemma sail_signal_word_uses_only_platform_flags meip seip ssip :
  bv_and platform_irq_bits (sail_platform_input meip seip ssip) =
    sail_platform_input meip seip ssip.
Proof.
  destruct (one_bit_choices meip) as [-> | ->];
  destruct (one_bit_choices seip) as [-> | ->];
  destruct (one_bit_choices ssip) as [-> | ->];
  apply bv_eq; vm_compute; reflexivity.
Qed.

Lemma sail_signal_word_has_only_six_irqs meip seip ssip :
  six_irq_mask (sail_platform_input meip seip ssip).
Proof.
  intros k H1 H3 H5 H7 H9 H11.
  rewrite <- sail_signal_word_uses_only_platform_flags.
  rewrite bv_bit_and_64, (platform_flags_use_only_defined_irqs k H1 H3 H5 H7 H9 H11).
  reflexivity.
Qed.

Lemma sail_supported_mip_preserves_six_irqs m :
  six_irq_mask m -> six_irq_mask (sail_supported_mask m).
Proof.
  intros Hmask k H1 H3 H5 H7 H9 H11. unfold sail_supported_mask.
  rewrite bv_bit_and_vec.
  apply andb_false_iff. right. exact (Hmask k H1 H3 H5 H7 H9 H11).
Qed.

Lemma sail_read_mip_has_only_six_irqs s :
  six_irq_mask (sail_mip_raw s) -> six_irq_mask (sail_mip_with_signals s).
Proof.
  intros Hraw k H1 H3 H5 H7 H9 H11.
  unfold sail_mip_with_signals. rewrite bv_bit_or_vec.
  apply orb_false_iff. split; [exact (Hraw k H1 H3 H5 H7 H9 H11) |].
  apply sail_supported_mip_preserves_six_irqs;
    first [apply sail_signal_word_has_only_six_irqs | assumption].
Qed.

Lemma six_irq_words_agree (a b : word64) :
  six_irq_mask a -> six_irq_mask b ->
  bv_bit a 1 = bv_bit b 1 -> bv_bit a 3 = bv_bit b 3 ->
  bv_bit a 5 = bv_bit b 5 -> bv_bit a 7 = bv_bit b 7 ->
  bv_bit a 9 = bv_bit b 9 -> bv_bit a 11 = bv_bit b 11 ->
  a = b.
Proof.
  intros Ha Hb H1 H3 H5 H7 H9 H11.
  apply bv_eq, Z.bits_inj_iff'. intros k Hk.
  replace k with (Z.of_N (Z.to_N k)) by now rewrite Z2N.id.
  change (bv_bit a (Z.to_N k) = bv_bit b (Z.to_N k)).
  destruct (N.eq_dec (Z.to_N k) 1) as [-> | Hneq1]; [exact H1 |].
  destruct (N.eq_dec (Z.to_N k) 3) as [-> | Hneq3]; [exact H3 |].
  destruct (N.eq_dec (Z.to_N k) 5) as [-> | Hneq5]; [exact H5 |].
  destruct (N.eq_dec (Z.to_N k) 7) as [-> | Hneq7]; [exact H7 |].
  destruct (N.eq_dec (Z.to_N k) 9) as [-> | Hneq9]; [exact H9 |].
  destruct (N.eq_dec (Z.to_N k) 11) as [-> | Hneq11]; [exact H11 |].
  now rewrite Ha, Hb by assumption.
Qed.

Theorem sail_read_mip_word_agrees fallback s cs irqs mtime :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  source_sail_mip_boundary cs irqs mtime s ->
  six_irq_mask (sail_mip_raw s) ->
  exists tr, sail_run (with_registers fallback) (Sail.read_mip ST.IncludePlatformInterrupts)
    s (get_mip cs irqs mtime) s tr.
Proof.
  intros HS Hr Hmask.
  destruct (sail_mip_with_signals_matches_source_irq_bits fallback cs irqs mtime s HS Hr)
    as (tr & Hrun & H1 & H3 & H5 & H7 & H9 & H11).
  assert (Hword : sail_mip_with_signals s = get_mip cs irqs mtime).
  { eapply six_irq_words_agree; try eassumption.
    - now apply sail_read_mip_has_only_six_irqs.
    - apply get_mip_six_irqs. }
  exists tr. now rewrite Hword in Hrun.
Qed.
