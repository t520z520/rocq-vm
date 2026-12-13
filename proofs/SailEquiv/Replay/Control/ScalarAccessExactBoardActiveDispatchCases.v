(** * Classify each active round by the sampled interrupt and actual Sail observation *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaObservedPendingInterrupt
  ScalarAccessBoardExactPmaActiveFetchOrExecute.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Theorem scalar_exact_board_active_dispatch_cases `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace :
  let selected := select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) in
  scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  sail_macro_step handle step_no false (fun _ => true) s (memory sys)
    waiting final final_mem trace ->
  match selected with
  | Some irq =>
      waiting = false /\
      sail_macro_observes_hart_outcome handle step_no false s (memory sys) waiting trace
        (HTrap true (interrupt_code irq) (Z_to_bv 64 0))
  | None =>
      exists step,
        sail_macro_observation handle step_no false (ST.HART_ACTIVE tt) s (memory sys) waiting trace
          (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting step) /\
        ((exists context, step = ST.Step_Fetch_Failure context) \/
         (exists execution info, step = ST.Step_Execute (execution, info)))
  end.
Proof.
  intros selected Hboundary Hwait Hrun.
  destruct selected as [irq|] eqn:Hselected.
  - destruct (scalar_exact_board_reachable_observed_pending_interrupt_round
      initial_ram disk sectors sys h s step_no irq waiting final final_mem trace
      Hboundary Hselected (or_introl Hwait) Hrun)
      as (Hactive & _ & _ & Hlabel & _).
    exact (conj Hactive Hlabel).
  - exact (scalar_exact_board_reachable_active_no_interrupt_reports_fetch_or_execution
      initial_ram disk sectors sys h s step_no waiting final final_mem trace
      (proj1 Hboundary) Hwait Hselected Hrun).
Qed.
