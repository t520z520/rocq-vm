(** * Generated CLINT timer word reads and board observations *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun BoardMmioTrace
  SailIrqUpdate ClintEquiv_Profile.

Import ListNotations.
Open Scope Z_scope.

Local Lemma clint_read_board_projection cfg pa width value :
  board_device_request cfg (BusLoad pa width RData) = true ->
  board_mmio_trace cfg [(BusLoad pa width RData, BusOk value)] =
    [(BusLoad pa width RData, BusOk value)].
Proof.
  intro Hdevice. unfold board_mmio_trace. cbn [flat_map].
  unfold board_mmio_transaction. now rewrite Hdevice.
Qed.

(** Generated CLINT also permits naturally aligned 32-bit reads of the low
    and high halves of mtime. These are separate source word-sized loads. *)
Theorem sail_clint_mtime_low_w4_load_agrees fallback st s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup r_mtime s = clint_mtime st ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.clint_load (ST.Load ST.Data) (ST.Physaddr (Z_to_bv 64 0x0200BFF8)) 4)
      s (Values.Ok (@Sail.zero_extend' 32 32
        (@subrange_vec_dec 64 (clint_mtime st) 31 0))) s tr.
Proof.
  intros Hhart Htime. eexists. unfold Sail.clint_load.
  do 3 (eapply SailRunNext; [reflexivity |]; cbn beta zeta; rewrite Hhart).
  eapply SailRunNext; [reflexivity |].
  cbn beta zeta.
  change (ST.register_lookup r_mtime s = clint_mtime st) in Htime.
  lazymatch goal with
  | |- sail_run _ _ _ _ _ ?tr =>
      change (sail_run (with_registers fallback)
        (ST.returnM (@Values.Ok (mword 32) (ST.physaddr * ST.ExceptionType)
          (@Sail.zero_extend' 32 32
            (@subrange_vec_dec 64 (ST.register_lookup r_mtime s) 31 0))))
        s (Values.Ok (@Sail.zero_extend' 32 32
          (@subrange_vec_dec 64 (clint_mtime st) 31 0))) s tr)
  end.
  now rewrite Htime; constructor.
Qed.

Theorem sail_clint_mtime_high_w4_load_agrees fallback st s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup r_mtime s = clint_mtime st ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.clint_load (ST.Load ST.Data) (ST.Physaddr (Z_to_bv 64 0x0200BFFC)) 4)
      s (Values.Ok (@Sail.zero_extend' 32 32
        (@subrange_vec_dec 64 (clint_mtime st) 63 32))) s tr.
Proof.
  intros Hhart Htime. eexists. unfold Sail.clint_load.
  do 3 (eapply SailRunNext; [reflexivity |]; cbn beta zeta; rewrite Hhart).
  eapply SailRunNext; [reflexivity |].
  cbn beta zeta.
  change (ST.register_lookup r_mtime s = clint_mtime st) in Htime.
  lazymatch goal with
  | |- sail_run _ _ _ _ _ ?tr =>
      change (sail_run (with_registers fallback)
        (ST.returnM (@Values.Ok (mword 32) (ST.physaddr * ST.ExceptionType)
          (@Sail.zero_extend' 32 32
            (@subrange_vec_dec 64 (ST.register_lookup r_mtime s) 63 32))))
        s (Values.Ok (@Sail.zero_extend' 32 32
          (@subrange_vec_dec 64 (clint_mtime st) 63 32))) s tr)
  end.
  now rewrite Htime; constructor.
Qed.

Local Lemma sail_within_clint_mtime_low_w4 s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr (Z_to_bv 64 0x0200BFF8)) 4) s true s tr.
Proof.
  intro Hhart. eexists. unfold Sail.within_clint.
  eapply SailRunNext; [reflexivity |]. cbn beta zeta. rewrite Hhart.
  vm_compute. constructor.
Qed.

Local Lemma sail_within_clint_mtime_high_w4 s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr (Z_to_bv 64 0x0200BFFC)) 4) s true s tr.
Proof.
  intro Hhart. eexists. unfold Sail.within_clint.
  eapply SailRunNext; [reflexivity |]. cbn beta zeta. rewrite Hhart.
  vm_compute. constructor.
Qed.

Theorem sail_clint_mtime_low_w4_board_observation st s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  exists trace,
    sail_run (with_registers reject_effects)
      (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr (Z_to_bv 64 0x0200BFF8)) 4)
      s (Values.Ok (@Sail.zero_extend' 32 32
        (@subrange_vec_dec 64 (clint_mtime st) 31 0))) s trace /\
    clint_bus_step 0x02000000 0x10000 1
      (BusLoad (Z_to_bv 64 0x0200BFF8) W4 RData) st
      (BusOk (zext64 (bv_extract 0 32 (clint_mtime st)))) st /\
    board_mmio_trace (sail_clint_virt_config 0x1000)
      [(BusLoad (Z_to_bv 64 0x0200BFF8) W4 RData,
        BusOk (zext64 (bv_extract 0 32 (clint_mtime st))))] =
      [(BusLoad (Z_to_bv 64 0x0200BFF8) W4 RData,
        BusOk (zext64 (bv_extract 0 32 (clint_mtime st))))].
Proof.
  intros Hhart [Hmsip Hcmp Htime].
  destruct (sail_within_clint_mtime_low_w4 s Hhart) as [tw Hwithin].
  destruct (sail_clint_mtime_low_w4_load_agrees reject_effects st s Hhart Htime)
    as [tc Hload].
  exists (tw ++ tc). split.
  - unfold Sail.mmio_read. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hwithin |]. cbn beta iota zeta. exact Hload.
  - split.
    + eapply Clint_Load with (v := zext64 (bv_extract 0 32 (clint_mtime st))).
      * vm_compute; reflexivity.
      * unfold clint_read_reg. cbn. reflexivity.
    + apply clint_read_board_projection. vm_compute; reflexivity.
Qed.

Theorem sail_clint_mtime_high_w4_board_observation st s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  exists trace,
    sail_run (with_registers reject_effects)
      (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr (Z_to_bv 64 0x0200BFFC)) 4)
      s (Values.Ok (@Sail.zero_extend' 32 32
        (@subrange_vec_dec 64 (clint_mtime st) 63 32))) s trace /\
    clint_bus_step 0x02000000 0x10000 1
      (BusLoad (Z_to_bv 64 0x0200BFFC) W4 RData) st
      (BusOk (zext64 (bv_extract 32 32 (clint_mtime st)))) st /\
    board_mmio_trace (sail_clint_virt_config 0x1000)
      [(BusLoad (Z_to_bv 64 0x0200BFFC) W4 RData,
        BusOk (zext64 (bv_extract 32 32 (clint_mtime st))))] =
      [(BusLoad (Z_to_bv 64 0x0200BFFC) W4 RData,
        BusOk (zext64 (bv_extract 32 32 (clint_mtime st))))].
Proof.
  intros Hhart [Hmsip Hcmp Htime].
  destruct (sail_within_clint_mtime_high_w4 s Hhart) as [tw Hwithin].
  destruct (sail_clint_mtime_high_w4_load_agrees reject_effects st s Hhart Htime)
    as [tc Hload].
  exists (tw ++ tc). split.
  - unfold Sail.mmio_read. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hwithin |]. cbn beta iota zeta. exact Hload.
  - split.
    + eapply Clint_Load with (v := zext64 (bv_extract 32 32 (clint_mtime st))).
      * vm_compute; reflexivity.
      * unfold clint_read_reg. cbn. reflexivity.
    + apply clint_read_board_projection. vm_compute; reflexivity.
Qed.
