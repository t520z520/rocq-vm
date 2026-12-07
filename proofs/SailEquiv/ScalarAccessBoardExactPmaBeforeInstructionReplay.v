(** * Derive waiting, interrupts, and fetch faults before using instruction coverage *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule
  HartStateEquiv WfiBoundary DirectRelaxedBoard
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardRelatedReplay
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardControls ScalarAccessBoardMachinePmmFramedChain
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaObservedWfiRound
  ScalarAccessBoardExactPmaObservedPendingInterrupt ScalarAccessBoardExactPmaMixedPendingInterruptReplay
  ScalarAccessBoardExactPmaReflectObservedInterrupt ScalarAccessBoardExactPmaMixedObservedInterruptReplay
  ScalarAccessBoardExactPmaObservedFetchFault ScalarAccessBoardExactPmaActiveFetchOrExecute.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section BeforeInstructionReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_before_instruction_admissible_for
    (active_admissible : macro_input -> ST.regstate -> SailPhysicalMemory -> Prop) i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace execution info,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    sail_macro_observation handle (input_step_no i) false (ST.HART_ACTIVE tt) s mem waiting trace
      (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting (ST.Step_Execute (execution, info))) ->
    active_admissible i s mem.

Definition scalar_exact_board_before_instruction_admissible :=
  scalar_exact_board_before_instruction_admissible_for
    (scalar_exact_board_mixed_observed_interrupt_admissible initial_ram disk sectors).

Theorem scalar_exact_board_before_instruction_matcher_for active_admissible :
  scalar_exact_board_actual_macro_matcher initial_ram disk sectors active_admissible ->
  scalar_exact_board_actual_macro_matcher initial_ram disk sectors
    (scalar_exact_board_before_instruction_admissible_for active_admissible).
Proof.
  intros Hactive_match i sys h s waiting final final_mem trace Hboundary (Hexit & Htick & Hcovered) Hactual.
  pose proof Hboundary as ((Hreach & Hcoherent & Hrelated) & Hpmm).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_use_fixed_clock
    i s (board_memory sys) waiting final final_mem trace Hexit Htick Hactual) as Hfixed.
  set (fixed := {| input_irqs := input_irqs i; input_mtime := input_mtime i;
    input_step_no := input_step_no i; input_exit_wait := false; input_tick := fun _ => true |}).
  destruct (hart_wait h) eqn:Hwait.
  - assert (Hwaiting : scalar_exact_board_observed_wfi_input fixed s (board_memory sys)).
    { split; [reflexivity|]. split; [reflexivity|].
      destruct (scalar_exact_boundary_wait _ _ _ _ Hrelated Hwait) as (info & Hstate & _).
      now exists info. }
    destruct (scalar_exact_board_observed_wfi_round initial_ram disk sectors fixed sys h s
      waiting final final_mem trace Hboundary Hwaiting Hfixed)
      as (sys' & h' & _ & _ & _ & Hsteps & Hnext & Hmem).
    exists sys', h'. exact (conj Hsteps (conj Hnext Hmem)).
  - pose proof (R_hart_active h s (scalar_exact_boundary_hart _ _ _ _ Hrelated) Hwait) as Hactive.
    destruct (select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys))) as [irq |] eqn:Hselection.
    + destruct (scalar_exact_board_reachable_observed_pending_interrupt_round initial_ram disk sectors
        sys h s (input_step_no i) irq waiting final final_mem trace Hboundary Hselection
        (or_introl Hwait) Hfixed) as (_ & Hmemory & _ & _ & [[Hsteps _ _] _] & Hnext & _).
      do 2 eexists. exact (conj Hsteps (conj Hnext Hmemory)).
    + destruct (scalar_exact_board_reachable_active_no_interrupt_reports_fetch_or_execution initial_ram
        disk sectors sys h s (input_step_no i) waiting final final_mem trace
        (conj Hreach (conj Hcoherent Hrelated)) Hwait Hselection Hfixed)
        as (step & Htyped & [(context & ->) | (execution & info & ->)]).
      * assert (Hfault : scalar_exact_board_observed_fetch_fault_input fixed s (board_memory sys)).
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
          fixed sys h s waiting final final_mem trace (conj Hreach (conj Hcoherent Hrelated)) Hfault Hfixed)
          as (sys' & h' & (Hclock & _) & Hnext & Hmem & Hcontrols).
        destruct Hclock as [[Hsteps _ _] _].
        exists sys', h'. split; [exact Hsteps|]. split; [|exact Hmem].
        exact (conj Hnext (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)).
      * apply (Hactive_match i sys h s waiting final final_mem trace Hboundary); [|exact Hactual].
        eapply Hcovered; [reflexivity|exact Hboundary|exact Hactual|exact Htyped].
Qed.

Theorem scalar_exact_board_before_instruction_matcher :
  scalar_exact_board_actual_macro_matcher initial_ram disk sectors
    scalar_exact_board_before_instruction_admissible.
Proof.
  apply scalar_exact_board_before_instruction_matcher_for.
  exact (scalar_exact_board_mixed_observed_interrupt_matcher initial_ram disk sectors).
Qed.

Theorem scalar_exact_board_replay_before_instruction_schedule_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_before_instruction_admissible
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_board_related_sail_replay board boundary sys0 h0 s0 inputs boundaries sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  exact (scalar_exact_board_replay_actual_schedule_from_reset initial_ram disk sectors
    scalar_exact_board_before_instruction_admissible inputs boundaries sf memf
    scalar_exact_board_before_instruction_matcher Hschedule).
Qed.

End BeforeInstructionReplay.
