(** * Generated scalar CLINT timer reads and board bus observations *)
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

Local Definition sail_mtime_addr : paddr := Z_to_bv 64 0x0200BFF8.

Local Lemma sail_within_clint_mtime_w8 s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr sail_mtime_addr) 8) s true s tr.
Proof.
  intro Hhart. eexists. unfold Sail.within_clint, sail_mtime_addr.
  eapply SailRunNext; [reflexivity |].
  cbn beta zeta. rewrite Hhart. vm_compute. constructor.
Qed.

(** `mmio_read` performs its real CLINT range dispatch and then the generated
    `clint_load` register reads. Its architectural value agrees with the
    source timer register, and the corresponding board observation is exactly
    the CLINT `BusLoad` (read projection keeps the value intact). *)
Theorem sail_clint_mtime_w8_board_observation st s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  exists trace,
    sail_run (with_registers reject_effects)
      (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr sail_mtime_addr) 8)
      s (Values.Ok (clint_mtime st)) s trace /\
    clint_bus_step 0x02000000 0x10000 1
      (BusLoad sail_mtime_addr W8 RData) st (BusOk (clint_mtime st)) st /\
    board_mmio_transaction (sail_clint_virt_config 0x1000)
      (BusLoad sail_mtime_addr W8 RData, BusOk (clint_mtime st)) =
      [(BusLoad sail_mtime_addr W8 RData, BusOk (clint_mtime st))] /\
    board_mmio_trace (sail_clint_virt_config 0x1000)
      [(BusLoad sail_mtime_addr W8 RData, BusOk (clint_mtime st))] =
      [(BusLoad sail_mtime_addr W8 RData, BusOk (clint_mtime st))].
Proof.
  intros Hhart Hclint.
  destruct (sail_within_clint_mtime_w8 s Hhart) as [tw Hwithin].
  destruct (sail_clint_mtime_w8_load_agrees reject_effects st s Hhart Hclint)
    as [tc [Hload Htransaction]].
  exists (tw ++ tc). split.
  - unfold Sail.mmio_read. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hwithin |].
    cbn beta iota zeta. exact Hload.
  - split.
    + eapply Clint_Load with (v := clint_mtime st); vm_compute; reflexivity.
    + split.
      * unfold board_mmio_transaction, board_device_request.
        vm_compute. reflexivity.
      * unfold board_mmio_trace. cbn [flat_map board_mmio_transaction board_device_request].
        vm_compute. reflexivity.
Qed.
