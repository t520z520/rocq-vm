(** * Derive the interrupt trap profile after a reset-reachable WFI wake *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SeqMacroOutcome
  IrqEquivPriorityDispatch ScalarAccessBoardInitialBare
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardBeforeFetchClockMisa BoardCurrentPcAlignment
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiWaitingEndpoint.

From RocqVMProofs.SailEquiv Require ActualResetRHart.

Import ListNotations.
Open Scope Z_scope.

Section ReachableWakeTrap.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition reset := scalar_board_reset_sys 0x80000000 initial_ram disk sectors.

Theorem scalar_exact_board_reachable_wake_interrupt_conditions
    sys h inputs sysf hf sf count irq :
  let wake := retire_waiting_wfi (Nat.iter count tick_waiting_hart h) in
  let cs := hart_csr wake in
  let target := sail_target_of_source_irq cs (hart_priv wake) irq in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    reset sys ->
  clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sysf ->
  scalar_exact_board_source_waiting_schedule 0x80000000 sys h inputs
    (repeat HWfiIdle count ++ [HWfiWake]) sysf hf ->
  R_scalar_exact_board_boundary 0x80000000 sysf hf sf ->
  (target = ST.Machine ->
    (bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 0 \/
     bv_extract 0 2 (csr_mtvec cs) = Z_to_bv 2 1) /\
    bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) /\
  (target = ST.Supervisor ->
    bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 0 \/
    bv_extract 0 2 (csr_stvec cs) = Z_to_bv 2 1) /\
  legalize_epc (hart_pc wake) = hart_pc wake /\
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs.
Proof.
  intros wake cs target Hreach Hsteps Hwake Hboundary.
  assert (Hfinal : clos_refl_trans SysState
    (fun before after => exists event, sys_step board before event after) reset sysf).
  { eapply rt_trans; [exact Hreach|]. now apply scalar_exact_board_silent_steps_reachable. }
  pose proof (scalar_exact_boundary_hart0 _ _ _ _ Hboundary) as Hlookup.
  unfold reset, scalar_board_reset_sys in Hfinal.
  destruct (reachable_board_current_pc_bit0_clear board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sysf eq_refl Hfinal) as [_ Hpc].
  pose proof (legalize_epc_of_bit0_clear (hart_pc hf) (Hpc 0%nat hf Hlookup)) as Hepc.
  pose proof (scalar_exact_board_source_wfi_wake_endpoint
    0x80000000 sys h inputs _ sysf hf Hwake count eq_refl) as Hendpoint.
  change (hf = wake) in Hendpoint. subst hf.
  exact (scalar_board_reachable_before_fetch_trap_conditions board ActualResetRHart.reset_pc
    [] initial_ram disk sectors sysf wake Hfinal Hlookup Hepc irq).
Qed.
End ReachableWakeTrap.
