(** * Preserve the label and empty transaction list of an observed interrupt *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaObservedPendingInterrupt
  ScalarAccessBoardExactPmaReflectObservedInterrupt.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_observed_asynchronous_outcome_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall waiting final final_mem trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists cause trap_address,
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap true cause trap_address).

Theorem scalar_exact_board_observed_asynchronous_outcome_matcher `{FloatOps}
    initial_ram disk sectors :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_observed_asynchronous_outcome_input.
Proof.
  intros i sys h s waiting final final_mem trace Hexact Hpmm
    (Hexit & Htick & Hadmit) Hrun.
  pose proof (conj Hexact Hpmm :
    scalar_exact_board_machine_pmm_boundary initial_ram disk sectors sys h s) as Hboundary.
  destruct (Hadmit waiting final final_mem trace Hrun) as (cause & trap_address & Hobserve).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hrun) as Hfixed.
  rewrite Hexit in Hobserve.
  destruct Hexact as (_ & _ & Hrelation).
  destruct (scalar_exact_board_observed_asynchronous_trap_selects_interrupt
    sys h s (input_step_no i) waiting final final_mem trace cause trap_address
    Hrelation Hfixed Hobserve) as (Hactive & irq & Hselected & _).
  destruct (scalar_exact_board_reachable_observed_pending_interrupt_round initial_ram disk sectors
    sys h s (input_step_no i) irq waiting final final_mem trace Hboundary Hselected
    (or_introl Hactive) Hfixed)
    as (_ & Hmemory & Hsource & Hobserved & Hclock & [Hnext _] & Hcontrols).
  do 3 eexists. split; [exact Hmemory|].
  constructor.
  - exact Hsource.
  - now rewrite Hexit.
  - exact Hclock.
  - exact Hnext.
  - exact Hcontrols.
Qed.
