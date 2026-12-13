(** * MMIO observations at the generated Sail call boundary *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun BoardMmioTrace SigEquiv.

Import ListNotations.
Open Scope Z_scope.

(** A generated SIG version store returns success without emitting a
    register event containing its write value.  The routed board observation
    therefore has to retain the call argument alongside that event trace. *)
Theorem sail_sig_version_store_board_observation st s value :
  let req := BusStore (Z_to_bv 64 sail_sig_base) W4 (zext64 value) in
  let hartid_reg := ST.R_bitvector_64 ST.mhartid in
  let trace := [SI.IEvent (SI.RegRead hartid_reg None)
    (ST.register_lookup hartid_reg s)] in
  sail_sig_transaction req st = (BusOk (Z_to_bv 64 0), st) /\
  board_mmio_transaction (sail_rva20s64_board_config 0x1000)
    (req, BusOk (Z_to_bv 64 0)) =
    [(BusStore (Z_to_bv 64 sail_sig_base) W4
        (mmio_store_word W4 (zext64 value)), BusOk (Z_to_bv 64 0))] /\
  sail_run (with_registers reject_effects)
    (Sail.mmio_write (ST.Physaddr (Z_to_bv 64 sail_sig_base)) 4 value)
    s (Values.Ok true) s trace.
Proof.
  intros req hartid_reg trace. split.
  - reflexivity.
  - split.
    + unfold board_mmio_transaction.
      assert (Hdevice : board_device_request
          (sail_rva20s64_board_config 0x1000) req = true).
      { unfold req, board_device_request, req_in_sail_sig_range.
        vm_compute. reflexivity. }
      rewrite Hdevice. reflexivity.
    + destruct (sail_sig_version_store_leaves_device_state st s value)
        as [Hrun _].
      exact Hrun.
Qed.
