(** * MIP and board input reflection after a SIG platform word write *)
From Stdlib Require Import ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords MachineWord.
From RocqVM.Base Require Import BitOps.
From RocqVM.Bus Require Import CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import CSR.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate SigEquiv
  SailBoardInputs IrqEquivTimer IrqEquivTimerProfile IrqEquivUpdateFull
  ScalarAccessBoardExactPmaSigPlatformStoreGenerated ScalarAccessBoardSigHartFrame.

Open Scope Z_scope.

Theorem scalar_sig_platform_mip_after_write fallback level s :
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) (MachineWord.N_to_word 1 1) = true ->
  let written := scalar_sig_platform_set_interrupts level s in
  let value := bool_to_bv 1 level in
  exists trace, sail_run (with_registers fallback)
    (Sail.read_mip ST.IncludePlatformInterrupts) written
    (or_vec (ST.register_lookup r_mip s)
      (sail_supported_mask (sail_platform_input value value value))) written trace.
Proof.
  intros HS written value.
  pose proof (scalar_sig_platform_set_interrupts_reflect level s) as Hsig.
  unfold R_sail_sig in Hsig.
  destruct Hsig as (_ & Hmeip & Hseip & Hssip).
  assert (HS_written :
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa written)) (MachineWord.N_to_word 1 1) = true).
  { unfold written. rewrite scalar_sig_platform_set_interrupts_frame by discriminate. exact HS. }
  destruct (sail_read_mip_with_signals fallback written HS_written) as [trace Hrun].
  unfold sail_mip_with_signals in Hrun.
  change (ST.register_lookup r_sig_meip written = value) in Hmeip.
  change (ST.register_lookup r_sig_seip written = value) in Hseip.
  change (ST.register_lookup r_sig_ssip written = value) in Hssip.
  rewrite Hmeip, Hseip, Hssip in Hrun.
  assert (Hmip : ST.register_lookup r_mip written = ST.register_lookup r_mip s).
  { unfold written. apply scalar_sig_platform_set_interrupts_frame; discriminate. }
  exists trace. now rewrite Hmip in Hrun.
Qed.

Theorem scalar_sig_platform_msip_after_write fallback (ram_size step_no : Z) (exit_wait : bool) level sys s :
  R_sail_board_devices sys s ->
  let written := scalar_sig_platform_set_interrupts level s in
  exists trace, sail_run (with_registers fallback)
    (Sail.machine_software_interrupt_pending tt) written
    (bool_to_bv 1 (clint_get_msip (sys_clint sys) 0%nat || level)) written trace.
Proof.
  intros Hdevices written.
  exact (sail_board_msip_input fallback ram_size _ step_no exit_wait written
    (scalar_sig_platform_set_interrupts_reflects_board level sys s Hdevices)).
Qed.
