(** * Generated scalar CLINT compare writes and board observations *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun BoardMmioTrace
  SailIrqUpdate ClintEquiv_Profile ClintEquiv_TimerW8.

Import ListNotations.
Open Scope Z_scope.

Local Definition sail_mtimecmp0_addr : paddr := Z_to_bv 64 0x02004000.

Local Lemma sail_within_clint_mtimecmp0_w8 s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr sail_mtimecmp0_addr) 8) s true s tr.
Proof.
  intro Hhart. eexists. unfold Sail.within_clint, sail_mtimecmp0_addr.
  eapply SailRunNext; [reflexivity |].
  cbn beta zeta. rewrite Hhart. vm_compute. constructor.
Qed.

Local Lemma mmio_store_word_w8_identity (data : word64) :
  mmio_store_word W8 data = data.
Proof.
  unfold mmio_store_word, width_bytes_Z, width_bytes.
  assert (Hmod : bv_unsigned data mod 2 ^ 64 = bv_unsigned data).
  { apply Z.mod_small. pose proof (bv_unsigned_in_range 64 data) as Hrange.
    unfold bv_modulus in Hrange. cbn in Hrange. lia. }
  change (Z_to_bv 64 (bv_unsigned data mod 2 ^ 64) = data).
  now rewrite Hmod, Z_to_bv_bv_unsigned.
Qed.

(** Generated `mmio_write` dispatches to `clint_store`, writes mtimecmp[0],
    and projects to the same full-width source transaction and CLINT state. *)
Theorem sail_clint_mtimecmp0_w8_board_write_observation st s (data : word64) :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  let st' := mkClintState (clint_msip_map st)
    (<[0%nat := data]> (clint_mtimecmp_map st)) (clint_mtime st) in
  let s' := ST.register_set r_mtimecmp data s in
  exists trace,
    sail_run (with_registers reject_effects)
      (Sail.mmio_write (ST.Physaddr sail_mtimecmp0_addr) 8 data)
      s (Values.Ok true) s' trace /\
    clint_bus_step 0x02000000 0x10000 1
      (BusStore sail_mtimecmp0_addr W8 data) st
      (BusOk (Z_to_bv 64 0)) st' /\
    R_clint_hart_zero st' s' /\
    board_mmio_transaction (sail_clint_virt_config 0x1000)
      (BusStore sail_mtimecmp0_addr W8 data, BusOk (Z_to_bv 64 0)) =
      [(BusStore sail_mtimecmp0_addr W8 data, BusOk (Z_to_bv 64 0))] /\
    board_mmio_trace (sail_clint_virt_config 0x1000)
      [(BusStore sail_mtimecmp0_addr W8 data, BusOk (Z_to_bv 64 0))] =
      [(BusStore sail_mtimecmp0_addr W8 data, BusOk (Z_to_bv 64 0))].
Proof.
  intros Hhart Hclint st' s'.
  destruct (sail_within_clint_mtimecmp0_w8 s Hhart) as [tw Hwithin].
  destruct (sail_clint_mtimecmp_w8_store_agrees reject_effects st s data Hhart Hclint)
    as [tc [Hclint_write [Htransaction Hrelated]]].
  exists (tw ++ tc).
  split.
  - unfold Sail.mmio_write. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hwithin |]. cbn beta iota zeta. exact Hclint_write.
  - split.
    + eapply Clint_Store.
      * vm_compute; reflexivity.
    + split.
      * exact Hrelated.
      * split.
        -- assert (Hdevice : board_device_request (sail_clint_virt_config 0x1000)
               (BusStore sail_mtimecmp0_addr W8 data) = true) by (vm_compute; reflexivity).
           unfold board_mmio_transaction. rewrite Hdevice, mmio_store_word_w8_identity.
           reflexivity.
        -- assert (Hdevice : board_device_request (sail_clint_virt_config 0x1000)
               (BusStore sail_mtimecmp0_addr W8 data) = true) by (vm_compute; reflexivity).
           unfold board_mmio_trace. cbn [flat_map].
           unfold board_mmio_transaction. rewrite Hdevice, mmio_store_word_w8_identity.
           reflexivity.
Qed.
