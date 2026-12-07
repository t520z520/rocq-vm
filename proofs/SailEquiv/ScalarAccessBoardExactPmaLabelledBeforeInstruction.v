(** * Give automatically selected waiting, interrupts and fetch faults architectural labels *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  HartStateEquiv WfiBoundary ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaBeforeInstructionReplay
  ScalarAccessBoardExactPmaObservedPendingInterrupt ScalarAccessBoardExactPmaObservedFetchFault
  ScalarAccessBoardExactPmaActiveFetchOrExecute ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaLabelledWaiting.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ExactLabelledBeforeInstruction.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_labelled_before_instruction_matcher active_admissible :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors active_admissible ->
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    (scalar_exact_board_before_instruction_admissible_for initial_ram disk sectors active_admissible).
Proof.
  intros Hactive_match i sys h s waiting final final_mem trace Hinvariant Hpmm
    (Hexit & Htick & Hcovered) Hactual.
  pose proof Hinvariant as (_ & _ & Hboundary).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hactual) as Hfixed.
  destruct (hart_wait h) eqn:Hwait.
  - assert (Hwaiting : scalar_exact_board_labelled_waiting_input i s (board_memory sys)).
    { split; [exact Hexit|]. split; [exact Htick|].
      destruct (scalar_exact_boundary_wait _ _ _ _ Hboundary Hwait) as (info & Hstate & _).
      now exists info. }
    exact (scalar_exact_board_labelled_waiting_matcher initial_ram disk sectors i sys h s
      waiting final final_mem trace Hinvariant Hpmm Hwaiting Hactual).
  - pose proof (R_hart_active h s (scalar_exact_boundary_hart _ _ _ _ Hboundary) Hwait) as Hactive.
    destruct (select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys))) as [irq |] eqn:Hselection.
    + destruct (scalar_exact_board_reachable_observed_pending_interrupt_round initial_ram disk sectors
        sys h s (input_step_no i) irq waiting final final_mem trace (conj Hinvariant Hpmm) Hselection
        (or_introl Hwait) Hfixed) as (_ & Hmemory & Hsource & Hobserve & Hclock & [Hnext _] & Hcontrols).
      set (outcome := HTrap true (interrupt_code irq) (Z_to_bv 64 0)).
      set (next := apply_trap h true (interrupt_code irq) (Z_to_bv 64 0)).
      set (sys' := scalar_source_board_tick (scalar_source_board next sys (sys_ram sys))).
      exists sys', next, (mkHartMacroObservation outcome []). split; [exact Hmemory|].
      constructor; [exact Hsource| |exact Hclock|exact Hnext|exact Hcontrols].
      now rewrite Hexit.
    + destruct (scalar_exact_board_reachable_active_no_interrupt_reports_fetch_or_execution initial_ram
        disk sectors sys h s (input_step_no i) waiting final final_mem trace
        Hinvariant Hwait Hselection Hfixed)
        as (step & Htyped & [(context & ->) | (execution & info & ->)]).
      * set (fixed := {| input_irqs := input_irqs i; input_mtime := input_mtime i;
          input_step_no := input_step_no i; input_exit_wait := false; input_tick := fun _ => true |}).
        assert (Hfault : scalar_exact_board_observed_fetch_fault_input fixed s (board_memory sys)).
        { split; [reflexivity|]. split; [reflexivity|].
          intros other_wait other_final other_mem other_trace Hother.
          destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfixed Hother)
            as (Hwaiting & Hend & Hmem & Htrace_eq).
          subst other_wait other_final other_mem other_trace.
          exists context.
          change (sail_macro_observation handle (input_step_no i) false
            (ST.register_lookup SailPostlude.sail_hart_state_reg s) s (board_memory sys) waiting trace
            (observe_sail_macro_outcome (ST.register_lookup SailPostlude.sail_hart_state_reg s)
              false waiting (ST.Step_Fetch_Failure context))).
          now rewrite Hactive. }
        destruct (scalar_exact_board_match_observed_fetch_fault_round_with_controls initial_ram disk sectors
          fixed sys h s waiting final final_mem trace Hinvariant Hfault Hfixed)
          as (sys' & h' & (Hclock & txns & exc & fva & tlb & _ & Hsource & Hobserve) &
            Hnext & Hmemory & Hcontrols).
        exists sys', h', (mkHartMacroObservation (HTrap false (exception_code exc) fva) txns).
        split; [exact Hmemory|].
        constructor; [exact Hsource| |exact Hclock|exact Hnext|exact Hcontrols].
        now rewrite Hexit.
      * apply (Hactive_match i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hactual].
        eapply Hcovered; [reflexivity|exact (conj Hinvariant Hpmm)|exact Hactual|exact Htyped].
Qed.

End ExactLabelledBeforeInstruction.
