(** * Generated scalar CLINT MSIP word writes and board observations *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun BoardMmioTrace
  SailIrqUpdate ClintEquiv_Profile.

Import ListNotations.
Open Scope Z_scope.

Local Definition sail_msip0_addr : paddr := Z_to_bv 64 0x02000000.

Local Lemma sail_within_clint_msip0_w4 s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr sail_msip0_addr) 4) s true s tr.
Proof.
  intro Hhart. eexists. unfold Sail.within_clint, sail_msip0_addr.
  eapply SailRunNext; [reflexivity |].
  cbn beta zeta. rewrite Hhart. vm_compute. constructor.
Qed.

Local Lemma sail_clint_msip0_w4_store_agrees s old bit :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_bitvector_32 ST.msip) s = bool_to_bv 32 old ->
  exists tr,
    sail_run (with_registers reject_effects)
      (Sail.clint_store (ST.Physaddr sail_msip0_addr) 4 (bool_to_bv 32 bit))
      s (Values.Ok true)
      (ST.register_set (ST.R_bitvector_32 ST.msip) (bool_to_bv 32 bit) s) tr.
Proof.
  intros Hhart Hmsip. eexists. unfold Sail.clint_store, sail_msip0_addr.
  do 3 (eapply SailRunNext; [reflexivity |]; cbn beta zeta; rewrite Hhart).
  eapply SailRunNext; [reflexivity |].
  cbn beta zeta. rewrite Hmsip.
  eapply SailRunNext; [reflexivity |].
  destruct old, bit; constructor.
Qed.

Local Lemma sail_msip0_store_device_request bit :
  board_device_request (sail_clint_virt_config 0x1000)
    (BusStore sail_msip0_addr W4 (bool_to_bv 64 bit)) = true.
Proof.
  unfold board_device_request, req_in_sail_sig_range, req_in_range,
    sail_clint_virt_config, sail_msip0_addr, range_contains.
  vm_compute; try reflexivity; try lia.
Qed.

Local Lemma mmio_store_word_w4_bool bit :
  mmio_store_word W4 (bool_to_bv 64 bit) = bool_to_bv 64 bit.
Proof. destruct bit; vm_compute; reflexivity. Qed.

(** Generated `mmio_write` dispatches the W4 write to CLINT's MSIP[0] bit,
    agreeing with the source bus update and the board's projected trace. *)
Theorem sail_clint_msip0_w4_board_write_observation st s bit :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  let st' := mkClintState (<[0%nat := bit]> (clint_msip_map st))
    (clint_mtimecmp_map st) (clint_mtime st) in
  let s' := ST.register_set (ST.R_bitvector_32 ST.msip) (bool_to_bv 32 bit) s in
  exists trace,
    sail_run (with_registers reject_effects)
      (Sail.mmio_write (ST.Physaddr sail_msip0_addr) 4 (bool_to_bv 32 bit))
      s (Values.Ok true) s' trace /\
    clint_bus_step 0x02000000 0x10000 1
      (BusStore sail_msip0_addr W4 (bool_to_bv 64 bit)) st
      (BusOk (Z_to_bv 64 0)) st' /\
    R_clint_hart_zero st' s' /\
    board_mmio_transaction (sail_clint_virt_config 0x1000)
      (BusStore sail_msip0_addr W4 (bool_to_bv 64 bit),
       BusOk (Z_to_bv 64 0)) =
      [(BusStore sail_msip0_addr W4 (bool_to_bv 64 bit),
        BusOk (Z_to_bv 64 0))] /\
    board_mmio_trace (sail_clint_virt_config 0x1000)
      [(BusStore sail_msip0_addr W4 (bool_to_bv 64 bit),
        BusOk (Z_to_bv 64 0))] =
      [(BusStore sail_msip0_addr W4 (bool_to_bv 64 bit),
        BusOk (Z_to_bv 64 0))].
Proof.
  intros Hhart [Hmsip Hcmp Htime] st' s'.
  destruct (sail_within_clint_msip0_w4 s Hhart) as [tw Hwithin].
  destruct (sail_clint_msip0_w4_store_agrees s (clint_get_msip st 0)
      bit Hhart Hmsip) as [tc Hstore].
  exists (tw ++ tc). split.
  - unfold Sail.mmio_write. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hwithin |]. cbn beta iota zeta. exact Hstore.
  - split.
    + assert (Hwrite : clint_write_reg 1 st
          (bv_unsigned sail_msip0_addr - 0x02000000) W4 (bool_to_bv 64 bit) = st').
      { unfold clint_write_reg, sail_msip0_addr, st'. cbn.
        rewrite Z_to_bv_unsigned.
        replace (33554432 mod 2 ^ 64) with 33554432 by (vm_compute; reflexivity).
        cbn. destruct bit; reflexivity. }
      rewrite <- Hwrite. eapply Clint_Store; vm_compute; reflexivity.
    + split.
      * constructor.
        -- unfold r_msip, s'. rewrite register_lookup_set_same.
           unfold st', clint_get_msip. cbn [clint_msip_map]. rewrite lookup_insert.
           destruct bit; reflexivity.
        -- unfold s'. rewrite register_lookup_set_other by reflexivity. exact Hcmp.
        -- unfold s'. rewrite register_lookup_set_other by reflexivity. exact Htime.
      * split.
        -- assert (Hdevice := sail_msip0_store_device_request bit).
           unfold board_mmio_transaction. rewrite Hdevice, mmio_store_word_w4_bool.
           reflexivity.
        -- assert (Hdevice := sail_msip0_store_device_request bit).
           unfold board_mmio_trace. cbn [flat_map].
           unfold board_mmio_transaction. rewrite Hdevice, mmio_store_word_w4_bool.
           reflexivity.
Qed.
