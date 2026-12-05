From Stdlib Require Import ZArith Lia Bool.
From stdpp Require Import base decidable numbers bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import IrqEquivSelect PrivEquiv_MretSret.

Open Scope Z_scope.

Local Lemma bv64_bit_high (w : word64) k :
  (64 <= k)%N -> bv_bit w k = false.
Proof.
  intro Hk. unfold bv_bit.
  pose proof (bv_unsigned_in_range 64 w) as Hrange.
  change (0 <= bv_unsigned w < 2 ^ 64) in Hrange.
  rewrite <- (Z.mod_small (bv_unsigned w) (2 ^ 64) Hrange).
  apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma software_mip_mask_support : six_irq_mask mip_sw_mask.
Proof.
  intros k H1 H3 H5 H7 H9 H11. unfold bv_bit.
  change (Z.testbit (Z.lor (2 ^ 9) (Z.lor (2 ^ 5) (2 ^ 1))) (Z.of_N k) = false).
  rewrite !Z.lor_spec, !Z.pow2_bits_false by lia. reflexivity.
Qed.

Lemma get_mip_six_irqs cs irqs now_time :
  six_irq_mask (get_mip cs irqs now_time).
Proof.
  intros k H1 H3 H5 H7 H9 H11.
  destruct (N.lt_ge_cases k 64) as [Hk | Hk]; [|now apply bv64_bit_high].
  unfold get_mip. cbn beta zeta. destruct (sstc_enabled cs), (irq_ssip irqs);
    repeat rewrite bv_bit_bv_set_bit by lia;
    repeat match goal with
    | |- context [N.eqb ?i k] =>
        replace (N.eqb i k) with false by (symmetry; apply N.eqb_neq; lia)
    end;
    rewrite bv_bit_and_64, software_mip_mask_support by assumption;
    apply andb_false_r.
Qed.

Lemma six_irq_mask_and_left a b :
  six_irq_mask a -> six_irq_mask (bv_and a b).
Proof.
  intros Hmask k H1 H3 H5 H7 H9 H11. rewrite bv_bit_and_64.
  now rewrite Hmask by assumption.
Qed.

Lemma pending_interrupts_six_irqs cs irqs now_time :
  six_irq_mask (pending_interrupts cs irqs now_time).
Proof.
  unfold pending_interrupts. now apply six_irq_mask_and_left, get_mip_six_irqs.
Qed.

Corollary interrupt_priority_groups_supported cs irqs now_time :
  let pending := pending_interrupts cs irqs now_time in
  six_irq_mask (bv_and pending (bv_not (csr_mideleg cs))) /\
  six_irq_mask (bv_and pending (csr_mideleg cs)).
Proof.
  intro pending. split; apply six_irq_mask_and_left, pending_interrupts_six_irqs.
Qed.
