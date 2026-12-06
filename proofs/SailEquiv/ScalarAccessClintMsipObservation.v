(** * Generated scalar CLINT MSIP reads and board observations *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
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

Local Lemma sail_clint_msip0_w4_load_agrees st s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_bitvector_32 ST.msip) s =
    bool_to_bv 32 (clint_get_msip st 0) ->
  exists tr,
    sail_run (with_registers reject_effects)
      (Sail.clint_load (ST.Load ST.Data) (ST.Physaddr sail_msip0_addr) 4)
      s (Values.Ok (bool_to_bv 32 (clint_get_msip st 0))) s tr.
Proof.
  intros Hhart Hmsip. eexists. unfold Sail.clint_load, sail_msip0_addr.
  do 3 (eapply SailRunNext; [reflexivity |]; cbn beta zeta; rewrite Hhart).
  eapply SailRunNext; [reflexivity |].
  cbn beta zeta. rewrite Hmsip.
  lazymatch goal with
  | |- sail_run _ _ _ _ _ ?tr =>
      change (sail_run (with_registers reject_effects)
        (ST.returnM (@Values.Ok (mword 32) (ST.physaddr * ST.ExceptionType)
          (@Sail.zero_extend' 32 32 (bool_to_bv 32 (clint_get_msip st 0)))))
        s (Values.Ok (bool_to_bv 32 (clint_get_msip st 0))) s tr)
  end.
  assert (Hsame : @Sail.zero_extend' 32 32
      (bool_to_bv 32 (clint_get_msip st 0)) =
      bool_to_bv 32 (clint_get_msip st 0)).
  { destruct (clint_get_msip st 0); apply bv_eq; reflexivity. }
  rewrite Hsame. constructor.
Qed.

Local Lemma clint_read_board_projection cfg pa width value :
  board_device_request cfg (BusLoad pa width RData) = true ->
  board_mmio_trace cfg [(BusLoad pa width RData, BusOk value)] =
    [(BusLoad pa width RData, BusOk value)].
Proof.
  intro Hdevice. unfold board_mmio_trace. cbn [flat_map].
  unfold board_mmio_transaction. now rewrite Hdevice.
Qed.

Local Lemma sail_msip0_device_request :
  board_device_request (sail_clint_virt_config 0x1000)
    (BusLoad sail_msip0_addr W4 RData) = true.
Proof.
  unfold board_device_request, req_in_sail_sig_range, req_in_range,
    sail_clint_virt_config, sail_msip0_addr, range_contains.
  vm_compute; try reflexivity; try lia.
Qed.

(** `mmio_read` dispatches the W4 MSIP access into the generated CLINT
    register reader; the result agrees with the source bit and its bus
    observation remains unchanged by the board projection. *)
Theorem sail_clint_msip0_w4_board_observation st s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  exists trace,
    sail_run (with_registers reject_effects)
      (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr sail_msip0_addr) 4)
      s (Values.Ok (bool_to_bv 32 (clint_get_msip st 0))) s trace /\
    clint_bus_step 0x02000000 0x10000 1
      (BusLoad sail_msip0_addr W4 RData) st
      (BusOk (bool_to_bv 64 (clint_get_msip st 0))) st /\
    board_mmio_transaction (sail_clint_virt_config 0x1000)
      (BusLoad sail_msip0_addr W4 RData,
       BusOk (bool_to_bv 64 (clint_get_msip st 0))) =
      [(BusLoad sail_msip0_addr W4 RData,
        BusOk (bool_to_bv 64 (clint_get_msip st 0)))] /\
    board_mmio_trace (sail_clint_virt_config 0x1000)
      [(BusLoad sail_msip0_addr W4 RData,
       BusOk (bool_to_bv 64 (clint_get_msip st 0)))] =
      [(BusLoad sail_msip0_addr W4 RData,
        BusOk (bool_to_bv 64 (clint_get_msip st 0)))].
Proof.
  intros Hhart [Hmsip Hcmp Htime].
  destruct (sail_within_clint_msip0_w4 s Hhart) as [tw Hwithin].
  destruct (sail_clint_msip0_w4_load_agrees st s Hhart Hmsip) as [tc Hload].
  exists (tw ++ tc). split.
  - unfold Sail.mmio_read. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hwithin |]. cbn beta iota zeta. exact Hload.
  - split.
    + eapply Clint_Load with (v := bool_to_bv 64 (clint_get_msip st 0)).
      * vm_compute; reflexivity.
      * unfold clint_read_reg. cbn. reflexivity.
    + split.
      * unfold board_mmio_transaction. rewrite sail_msip0_device_request.
        reflexivity.
      * apply clint_read_board_projection. exact sail_msip0_device_request.
Qed.
