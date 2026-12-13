(** * Generated SC.D retirement after a translation updates Sail's TLB *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import Ast CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  XRegBridge LrScEquiv SailPhysicalBus SailScalarPhysicalBus ScalarAccessPaging
  ScalarAccessBareTranslation ScalarAccessBoardScWrite ScalarAccessBoardScVmemWrite
  ScalarAccessBoardScVmemExec ScalarAccessBoardLrReservationState
  ScalarAccessPmaRangeComposition SailPostlude ScalarAccessLoadState.

Open Scope Z_scope.

Theorem sail_board_sc_exec_w8_after_translation board h s translated mem mem_final aq rl rs1 rs2 rd success tvmem :
  let handle := sail_scalar_physical_effects board in
  let result := sail_sc_result_value success in
  R_hart h s ->
  R_hart h translated ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (Sail.zeros' 64) 8 (read_xreg h rs2)
      (ST.StoreConditional (aq, rl, ST.Data)) (aq && rl) rl true)
    (s, mem) (Values.Ok success) (translated, mem_final) tvmem ->
  exists trace,
    sail_run handle
      (Sail.execute_STORECON aq rl (ST.Regidx rs2) (ST.Regidx rs1) 8 (ST.Regidx rd))
      (s, mem) Sail.RETIRE_SUCCESS
      (sail_xwrite (scalar_sail_set_reservation translated None) rd result, mem_final) trace /\
    R_hart (write_xreg (set_reservation h None) rd result)
      (sail_xwrite (scalar_sail_set_reservation translated None) rd result).
Proof.
  intros handle result Hrelated Htranslated Hvmem.
  destruct (sail_rX_bits_runs reject_effects s rs2) as [tread Hread].
  pose proof (R_hart_xregs h s Hrelated rs2) as Hsrc.
  rewrite <- Hsrc in Hread.
  destruct (sail_wX_bits_runs reject_effects translated rd result) as [twrite Hwrite].
  set (written := sail_xwrite translated rd result).
  assert (Hclear : exists tr, sail_run (with_registers reject_effects)
    (Sail.cancel_reservation tt) written tt (scalar_sail_set_reservation written None) tr).
  { unfold Sail.cancel_reservation, scalar_sail_set_reservation.
    eexists. econstructor; [reflexivity | constructor]. }
  destruct Hclear as [tclear Hclear].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hread) as Hread'.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem_final _ _ _ _ _ _ Hwrite) as Hwrite'.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem_final _ _ _ _ _ _ Hclear) as Hclear'.
  destruct (sail_execute_storecon_w8_from_vmem handle aq rl rs1 rs2 rd (read_xreg h rs2)
    (s, mem) (translated, mem_final) (written, mem_final)
    (scalar_sail_set_reservation written None, mem_final) success tread tvmem twrite tclear Hread' Hvmem Hwrite' Hclear') as [trace Hrun].
  assert (Hcommute : scalar_sail_set_reservation written None =
      sail_xwrite (scalar_sail_set_reservation translated None) rd result).
  { unfold written, scalar_sail_set_reservation, sail_reservation_addr_reg, sail_xwrite.
    destruct (sail_xreg rd); [destruct translated |]; reflexivity. }
  rewrite Hcommute in Hrun.
  exists trace. split; [exact Hrun |].
  apply R_hart_write_xreg. now apply scalar_R_hart_set_reservation.
Qed.
