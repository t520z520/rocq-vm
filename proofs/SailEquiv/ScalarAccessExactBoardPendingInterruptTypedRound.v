(** Typed clocked round for a selected pending interrupt. *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailMacroOutcome.
From RocqVMProofs.SailEquiv Require Import BoundaryOutcomeAgreement.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import IrqEquivSelect.
From RocqVMProofs.SailEquiv Require Import IrqEquivPriorityDispatch.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardInitialBare.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClockSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import ScalarAccessReadRunInversion.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardPendingInterruptControls.

Import ListNotations.
Open Scope Z_scope.

Local Definition int_board := sail_rva20s64_board_config 0x80000000.
Local Definition int_handle := sail_scalar_physical_effects int_board.
Local Definition int_memory (sys : SysState) := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_pending_interrupt_typed_round `{FloatOps}
    initial_ram disk sectors i sys h s irq :
  let sys1 := scalar_source_board_tick
    (scalar_source_board (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0)) sys (sys_ram sys)) in
  let h1 := apply_trap h true (interrupt_code irq) (Z_to_bv 64 0) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs int_board sys 0) (clint_mtime (sys_clint sys)) = Some irq ->
  (sail_target_of_source_irq (hart_csr h) (hart_priv h) irq = ST.Machine ->
    (bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
     bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1) /\
    bv_bit (csr_mstatus (hart_csr h)) 39 = false /\ bv_bit (csr_mstatus (hart_csr h)) 38 = false) ->
  (sail_target_of_source_irq (hart_csr h) (hart_priv h) irq = ST.Supervisor ->
    bv_extract 0 2 (csr_stvec (hart_csr h)) = Z_to_bv 2 0 \/
    bv_extract 0 2 (csr_stvec (hart_csr h)) = Z_to_bv 2 1) ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus (hart_csr h)) = csr_mstatus (hart_csr h) ->
  input_exit_wait i = false -> macro_ticks_once i ->
  exists final trace,
    scalar_exact_board_ram_outcome_round initial_ram disk sectors i sys h s
      false sys1 h1 final trace
      (mkHartMacroObservation (HTrap true (interrupt_code irq) (Z_to_bv 64 0)) []) /\
    sail_macro_step int_handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s (int_memory sys) false final (int_memory sys1) trace.
Proof.
  intros sys1 h1 (Hreach & Hcoherent & Hboundary) Hwait Hselected
    Hmachine Hsupervisor Hepc Hsd Hexit Hticks.
  destruct (scalar_exact_board_pending_interrupt_macro_with_controls
      0x80000000 sys h s (input_step_no i) irq Hboundary Hwait Hselected
      Hmachine Hsupervisor Hepc Hsd)
    as (final & trace & Hsource & Hrun & Hobserve & Hclocked & Hexact & Hcontrols).
  pose proof Hclocked as [[Hschedule _ _] _].
  assert (Hreach1 : clos_refl_trans SysState
      (fun before after => exists event, sys_step int_board before event after)
      (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys1).
  { eapply rt_trans; [exact Hreach|].
    apply scalar_exact_board_silent_steps_reachable. exact Hschedule. }
  assert (Hcoherent1 : icache_byte_matches_ram (sys_ram sys1) (hart_icache h1)).
  { change (icache_byte_matches_ram (sys_ram sys1)
      (hart_icache (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0)))).
    unfold apply_trap, take_trap. cbn beta zeta. destruct (_ && _); exact Hcoherent. }
  assert (Hinv1 : scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys1 h1 final).
  { exact (conj Hreach1 (conj Hcoherent1 Hexact)). }
  exists final, trace. split.
  - constructor.
    + exact Hsource.
    + change (sail_macro_observes_hart_outcome int_handle (input_step_no i)
        (input_exit_wait i) s (int_memory sys) false trace
          (HTrap true (interrupt_code irq) (Z_to_bv 64 0))).
      rewrite Hexit. exact Hobserve.
    + exact Hclocked.
    + exact Hinv1.
    + exact Hcontrols.
  - rewrite Hexit.
    unfold sail_macro_step, sail_macro_program in Hrun |- *.
    destruct (scalar_sail_run_bind_inversion _ _ _ _ _ _ _ Hrun)
      as (after_step & result & tstep & tclock & Hstep & Hclock & ->).
    eapply sail_run_bind; [exact Hstep|].
    rewrite (Hticks result). exact Hclock.
Qed.

