(** * A MIP read after any accepted platform mask reflects the updated SIG lines *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import SailInterruptGenerator.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate SigEquiv
  IrqEquivTimer IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessBoardSigStoreRouteFocused ScalarAccessBoardExactPmaSigPlatformStoreAccepted.

Open Scope Z_scope.

Theorem scalar_sig_platform_accepted_word_then_read_mip (value : word32) sig sig' s :
  sail_sig_platform_write sig (zext64 value) = Some sig' ->
  R_sail_sig sig s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) (MachineWord.N_to_word 1 1) = true ->
  exists post write_trace read_trace,
    sail_run (with_registers reject_effects)
      (Sail.mmio_write (ST.Physaddr scalar_board_sig_platform_write_pa_focused) 4 value)
      s (Values.Ok true) post write_trace /\
    R_sail_sig sig' post /\
    sail_run (with_registers reject_effects) (Sail.read_mip ST.IncludePlatformInterrupts) post
      (or_vec (ST.register_lookup r_mip s)
        (sail_supported_mask (sail_platform_input (bool_to_bv 1 (sail_sig_meip sig'))
          (bool_to_bv 1 (sail_sig_seip sig')) (bool_to_bv 1 (sail_sig_ssip sig')))))
      post read_trace.
Proof.
  intros Hwrite Hsig Hmisa.
  destruct (scalar_sig_platform_accepted_word_runs value sig sig' s Hwrite Hsig Hmisa)
    as (post & write_trace & Hrun & Hsig' & Hframe).
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa post)) (MachineWord.N_to_word 1 1) = true).
  { rewrite Hframe by discriminate. exact Hmisa. }
  destruct (sail_read_mip_with_signals reject_effects post HS) as (read_trace & Hread).
  exists post, write_trace, read_trace. split; [exact Hrun|]. split; [exact Hsig'|].
  destruct Hsig' as (_ & Hmeip & Hseip & Hssip).
  unfold sail_mip_with_signals, r_sig_meip, r_sig_seip, r_sig_ssip in Hread.
  rewrite Hmeip, Hseip, Hssip, (Hframe r_mip) in Hread by discriminate.
  exact Hread.
Qed.
