(** * Add exact LR, SC, AMO and FCLASS rounds to labelled board replay *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailMacro SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  SeqMacroOutcome ScheduledOutcomeUniqueness DirectRelaxedBoard
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaBeforeInstructionReplay
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaLabelledBeforeInstruction
  ScalarAccessBoardExactPmaLabelledSystemReplay ScalarAccessBoardExactPmaDataOutcomeSchedule
  ScalarAccessBoardExactPmaLrSchedule ScalarAccessBoardExactPmaScSchedule
  ScalarAccessBoardExactPmaAmoSchedule ScalarAccessBoardExactPmaFpClassSchedule.

Open Scope Z_scope.

Section ExactLabelledAtomicReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_labelled_atomic_active_input i s mem : Prop :=
  scalar_exact_board_labelled_system_active_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_lr_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_sc_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_amo_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_fp_class_input i s mem.

Theorem scalar_exact_board_labelled_atomic_active_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors scalar_exact_board_labelled_atomic_active_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm
    [Hprior | [Hlr | [Hsc | [Hamo | Hclass]]]] Hrun.
  - exact (scalar_exact_board_labelled_system_active_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hprior Hrun).
  - exact (scalar_exact_board_observed_lr_outcome_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hlr Hrun).
  - exact (scalar_exact_board_observed_sc_outcome_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hsc Hrun).
  - exact (scalar_exact_board_observed_amo_outcome_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hamo Hrun).
  - exact (scalar_exact_board_observed_fp_class_outcome_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hclass Hrun).
Qed.

Definition scalar_exact_board_labelled_atomic_input :=
  scalar_exact_board_data_outcome_input initial_ram disk sectors
    (scalar_exact_board_before_instruction_admissible_for initial_ram disk sectors
      scalar_exact_board_labelled_atomic_active_input).

Theorem scalar_exact_board_replay_labelled_atomic_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_labelled_atomic_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_data_outcome_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    sail_schedule_outcomes handle s0 (board_memory sys0) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  destruct (scalar_exact_board_replay_data_outcome_schedule_from_reset initial_ram disk sectors
    (scalar_exact_board_before_instruction_admissible_for initial_ram disk sectors
      scalar_exact_board_labelled_atomic_active_input) inputs boundaries sf memf
    (scalar_exact_board_labelled_before_instruction_matcher initial_ram disk sectors
      scalar_exact_board_labelled_atomic_active_input scalar_exact_board_labelled_atomic_active_matcher)
    Hschedule) as (sysf & hf & observations & Hreplay & Hrelaxed & Hboundary & Hmemory).
  exists sysf, hf, observations. split; [exact Hreplay|]. split; [|exact (conj Hrelaxed (conj Hboundary Hmemory))].
  exact (scalar_exact_board_data_outcome_schedule_projects_outcomes initial_ram disk sectors
    sys0 h0 s0 inputs boundaries observations sysf hf Hreplay).
Qed.

End ExactLabelledAtomicReplay.
