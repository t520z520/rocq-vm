(** * Generated scalar CLINT compare reads and board observations *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun BoardMmioTrace
  ClintEquiv_Profile ClintEquiv_TimerW8.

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

Local Lemma clint_compare_read_board_projection cfg pa width value :
  board_device_request cfg (BusLoad pa width RData) = true ->
  board_mmio_trace cfg [(BusLoad pa width RData, BusOk value)] =
    [(BusLoad pa width RData, BusOk value)].
Proof.
  intro Hdevice. unfold board_mmio_trace. cbn [flat_map].
  unfold board_mmio_transaction. now rewrite Hdevice.
Qed.

(** `mmio_read` dispatches into the generated CLINT reader; the result and
    projected bus observation agree with the source mtimecmp[0] load. *)
Theorem sail_clint_mtimecmp0_w8_board_observation st s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  exists trace,
    sail_run (with_registers reject_effects)
      (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr sail_mtimecmp0_addr) 8)
      s (Values.Ok (clint_get_mtimecmp st 0)) s trace /\
    clint_bus_step 0x02000000 0x10000 1
      (BusLoad sail_mtimecmp0_addr W8 RData) st
      (BusOk (clint_get_mtimecmp st 0)) st /\
    board_mmio_transaction (sail_clint_virt_config 0x1000)
      (BusLoad sail_mtimecmp0_addr W8 RData, BusOk (clint_get_mtimecmp st 0)) =
      [(BusLoad sail_mtimecmp0_addr W8 RData, BusOk (clint_get_mtimecmp st 0))] /\
    board_mmio_trace (sail_clint_virt_config 0x1000)
      [(BusLoad sail_mtimecmp0_addr W8 RData, BusOk (clint_get_mtimecmp st 0))] =
      [(BusLoad sail_mtimecmp0_addr W8 RData, BusOk (clint_get_mtimecmp st 0))].
Proof.
  intros Hhart Hclint.
  destruct (sail_within_clint_mtimecmp0_w8 s Hhart) as [tw Hwithin].
  destruct (sail_clint_mtimecmp_w8_load_agrees reject_effects st s Hhart Hclint)
    as [tc [Hload _]].
  exists (tw ++ tc). split.
  - unfold Sail.mmio_read. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hwithin |].
    cbn beta iota zeta. exact Hload.
  - split.
    + eapply Clint_Load with (v := clint_get_mtimecmp st 0).
      * vm_compute; reflexivity.
      * unfold clint_read_reg. cbn. reflexivity.
    + split.
      * unfold board_mmio_transaction, board_device_request.
        vm_compute; reflexivity.
      * apply clint_compare_read_board_projection. vm_compute; reflexivity.
Qed.
