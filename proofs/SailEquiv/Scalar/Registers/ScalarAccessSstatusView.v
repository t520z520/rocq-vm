(** * The source-readable supervisor view of mstatus. *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge CsrEquiv_Mstatus
  PrivEquiv_MretSret IrqEquivMtiComposition IrqEquivSelect.

Import ListNotations.
Open Scope Z_scope.

Definition sstatus_fixed_fields_clear (word : word64) : Prop :=
  bv_bit word 9 = false /\ bv_bit word 10 = false /\ bv_bit word 23 = false.

Local Ltac solve_sstatus_view_bit Hvs0 Hvs1 Hspelp :=
  repeat match goal with
  | |- context [N.leb ?u ?v] =>
    let flag := eval vm_compute in (N.leb u v) in change (N.leb u v) with flag
  | |- context [N.ltb ?u ?v] =>
    let flag := eval vm_compute in (N.ltb u v) in change (N.ltb u v) with flag
  end;
  match goal with
  | |- context [bv_bit sstatus_read_mask ?index] =>
    let flag := eval vm_compute in (bv_bit sstatus_read_mask index) in
    change (bv_bit sstatus_read_mask index) with flag
  end;
  cbn [andb];
  rewrite ?bv_bit_extract_gen by lia;
  now rewrite ?Hvs0, ?Hvs1, ?Hspelp, ?Bool.andb_false_r, ?Bool.andb_true_r.

Theorem sail_sstatus_lower_view_agrees word :
  sstatus_fixed_fields_clear word ->
  sstatus_lower_val word = bv_and word sstatus_read_mask.
Proof.
  intros (Hvs0 & Hvs1 & Hspelp).
  apply bv64_eq_by_testbit. intros j Hj.
  rewrite bv_bit_and_64 by exact Hj.
  unfold sstatus_lower_val, Sail._get_Mstatus_SD, Sail._get_Mstatus_UXL,
    Sail._get_Mstatus_SPELP, Sail._get_Mstatus_MXR, Sail._get_Mstatus_SUM,
    Sail._get_Mstatus_XS, Sail._get_Mstatus_FS, Sail._get_Mstatus_VS,
    Sail._get_Mstatus_SPP, Sail._get_Mstatus_SPIE,
    Sail._get_Mstatus_SIE, subrange_vec_dec.
  rewrite !autocast_refl. unfold to_word_idx.
  rewrite !MachineWord.cast_idx_refl.
  change (bv_bit
    (MachineWord.update_slice
      (MachineWord.update_slice
        (MachineWord.update_slice
          (MachineWord.update_slice
            (MachineWord.update_slice
              (MachineWord.update_slice
                (MachineWord.update_slice
                  (MachineWord.update_slice
                    (MachineWord.update_slice
                      (MachineWord.update_slice
                        (MachineWord.update_slice
                          (MachineWord.update_slice
                            (Z_to_bv 64 0)
                            63%N (bv_extract 63%N 1%N word))
                          32%N (bv_extract 32%N 2%N word))
                        24%N (Z_to_bv 1 0))
                      23%N (bv_extract 23%N 1%N word))
                    19%N (bv_extract 19%N 1%N word))
                  18%N (bv_extract 18%N 1%N word))
                15%N (bv_extract 15%N 2%N word))
              13%N (bv_extract 13%N 2%N word))
            9%N (bv_extract 9%N 2%N word))
          8%N (bv_extract 8%N 1%N word))
        5%N (bv_extract 5%N 1%N word))
      1%N (bv_extract 1%N 1%N word)) j =
    (bv_bit word j && bv_bit sstatus_read_mask j)%bool).
  rewrite !update_slice_eq_bv_set_field by lia.
  rewrite !bv_bit_bv_set_field by lia.
  assert (Hcases : In j (map N.of_nat (seq 0 64))).
  { rewrite <- (N2Nat.id j) at 1. apply in_map. apply in_seq. lia. }
  cbn in Hcases.
  do 64 (destruct Hcases as [Hcase | Hcases];
    [subst j; solve_sstatus_view_bit Hvs0 Hvs1 Hspelp |]).
  contradiction.
Qed.

Theorem sail_sstatus_view_agrees cs :
  sstatus_fixed_fields_clear (csr_mstatus cs) ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  sstatus_lower_val (csr_mstatus cs) = get_sstatus cs.
Proof.
  intros Hfixed Hsd. unfold get_sstatus. rewrite Hsd.
  exact (sail_sstatus_lower_view_agrees (csr_mstatus cs) Hfixed).
Qed.
