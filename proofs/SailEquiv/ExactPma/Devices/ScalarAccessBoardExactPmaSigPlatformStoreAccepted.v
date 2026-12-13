(** * Generated execution for every source-accepted platform interrupt word *)
From Stdlib Require Import ZArith.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import SailInterruptGenerator.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SigEquiv IrqEquivTimerProfile
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaSigPlatformStoreMasks
  ScalarAccessBoardExactPmaSigPlatformStoreMasksCoverage.

Theorem scalar_sig_platform_accepted_word_runs (value : word32) sig sig' s :
  sail_sig_platform_write sig (zext64 value) = Some sig' ->
  R_sail_sig sig s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) (MachineWord.N_to_word 1 1) = true ->
  exists post trace,
    sail_run (with_registers reject_effects)
      (Sail.mmio_write (ST.Physaddr scalar_board_sig_platform_write_pa_focused) 4 value)
      s (Values.Ok true) post trace /\
    R_sail_sig sig' post /\
    (forall r,
      r <> ST.R_bitvector_1 ST.sig_ssip -> r <> ST.R_bitvector_1 ST.sig_msip ->
      r <> ST.R_bitvector_1 ST.sig_seip -> r <> ST.R_bitvector_1 ST.sig_meip ->
      ST.register_lookup r post = ST.register_lookup r s).
Proof.
  intros Hwrite Hsig Hmisa.
  pose proof (scalar_sig_platform_supported_word_is_mask value sig sig' Hwrite) as Hmask.
  set (level := bv_bit value 31) in *.
  set (meip := bv_bit value 11) in *.
  set (seip := bv_bit value 9) in *.
  set (msip := bv_bit value 3) in *.
  set (ssip := bv_bit value 1) in *.
  rewrite Hmask, scalar_sig_platform_mask_word_source in Hwrite.
  injection Hwrite as <-.
  destruct (scalar_sig_platform_set_mask_runs level meip seip msip ssip s Hmisa)
    as (trace & Hrun).
  exists (scalar_sig_platform_set_mask level meip seip msip ssip s), trace.
  split; [now rewrite Hmask |].
  split.
  - apply scalar_sig_platform_set_mask_reflect. exact Hsig.
  - apply scalar_sig_platform_set_mask_frame.
Qed.
