(** * Derive both successful and illegal WFI outcomes in mixed reset replay *)
From Stdlib Require Import ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule DirectRelaxedBoard
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardRelatedReplay
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMixedPendingInterruptReplay
  ScalarAccessBoardExactPmaBeforeInstructionReplay ScalarAccessBoardExactPmaObservedInstructionReplay
  ScalarAccessBoardExactPmaObservedWfiEntry ScalarAccessBoardExactPmaObservedUserWfiTrap
  WfiEquiv_ActiveBody.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_observation_is_wfi_outcome (execution : ST.ExecutionResult) info : bool :=
  match execution with
  | ST.Enter_Wait ST.WAIT_WFI | ST.Illegal_Instruction tt =>
      bool_decide (ST.instr_info_instbits info = wfi_base_word)
  | _ => false
  end.

Local Lemma scalar_observation_is_wfi_outcome_sound execution info :
  scalar_observation_is_wfi_outcome execution info = true ->
  (execution = ST.Enter_Wait ST.WAIT_WFI \/ execution = ST.Illegal_Instruction tt) /\
  ST.instr_info_instbits info = wfi_base_word.
Proof.
  destruct execution as [| |reason|[]| | | | | | |]; try discriminate.
  - destruct reason; try discriminate.
    intro Hbits. split; [now left|]. now apply bool_decide_eq_true in Hbits.
  - intro Hbits. split; [now right|]. now apply bool_decide_eq_true in Hbits.
Qed.

Section AutomaticWfiOutcomes.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_observed_instruction_or_wfi_trap_admissible i s mem : Prop :=
  scalar_exact_board_observed_instruction_admissible initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_user_wfi_trap_input i s mem.

Theorem scalar_exact_board_observed_instruction_or_wfi_trap_matcher :
  scalar_exact_board_actual_macro_matcher initial_ram disk sectors
    scalar_exact_board_observed_instruction_or_wfi_trap_admissible.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary [Hcovered | Hfault] Hrun.
  - exact (scalar_exact_board_observed_instruction_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hcovered Hrun).
  - exact (scalar_exact_board_observed_user_wfi_trap_input_round initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hfault Hrun).
Qed.

Definition scalar_exact_board_automatic_wfi_outcomes_schedule_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace execution info,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    sail_macro_observation handle (input_step_no i) false (ST.HART_ACTIVE tt) s mem waiting trace
      (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting (ST.Step_Execute (execution, info))) ->
    scalar_observation_is_wfi_outcome execution info = false ->
    scalar_exact_board_observed_instruction_admissible initial_ram disk sectors i s mem.

Theorem scalar_exact_board_automatic_wfi_outcomes_input_is_before_instruction i s mem :
  scalar_exact_board_automatic_wfi_outcomes_schedule_input i s mem ->
  scalar_exact_board_before_instruction_admissible_for initial_ram disk sectors
    scalar_exact_board_observed_instruction_or_wfi_trap_admissible i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  split; [exact Hexit|]. split; [intros waiting; now rewrite Htick|].
  intros sys h waiting final final_mem trace execution info Hmem Hboundary Hrun Htyped.
  destruct (scalar_observation_is_wfi_outcome execution info) eqn:Hwfi.
  2: left; exact (Hadmit sys h waiting final final_mem trace execution info Hmem Hboundary Hrun Htyped Hwfi).
  destruct (scalar_observation_is_wfi_outcome_sound _ _ Hwfi) as (Hcase & Hbits).
  set (initial := ST.register_lookup SailPostlude.sail_hart_state_reg s).
  assert (Hobs : forall other_wait other_final other_mem other_trace,
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem other_wait other_final other_mem other_trace ->
    sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem other_wait other_trace
      (observe_sail_macro_outcome initial (input_exit_wait i) other_wait (ST.Step_Execute (execution, info)))).
  { intros other_wait other_final other_mem other_trace Hother.
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hother)
      as (Hwaiting & Hend & Hfinal_mem & Htrace).
    subst other_wait other_final other_mem other_trace.
    pose proof (proj1 Htyped) as Hactive.
    change (initial = ST.HART_ACTIVE tt) in Hactive.
    now rewrite Hexit, Hactive. }
  destruct Hcase as [-> | ->].
  - left. right. right. left.
    split; [exact Hexit|]. split; [exact Htick|].
    intros w f m t Hstep. exists info. exact (conj (Hobs w f m t Hstep) Hbits).
  - right.
    split; [exact Hexit|]. split; [exact Htick|].
    intros w f m t Hstep. exists info. exact (conj (Hobs w f m t Hstep) Hbits).
Qed.

Theorem scalar_exact_board_replay_automatic_wfi_outcomes_schedule_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_automatic_wfi_outcomes_schedule_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_board_related_sail_replay board boundary sys0 h0 s0 inputs boundaries sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  assert (Hlift : forall s mem schedule_inputs schedule_boundaries final final_mem,
    sail_macro_schedule handle scalar_exact_board_automatic_wfi_outcomes_schedule_input
      s mem schedule_inputs schedule_boundaries final final_mem ->
    sail_macro_schedule handle (scalar_exact_board_before_instruction_admissible_for
      initial_ram disk sectors scalar_exact_board_observed_instruction_or_wfi_trap_admissible)
      s mem schedule_inputs schedule_boundaries final final_mem).
  { induction 1.
    - constructor.
    - econstructor; [now apply scalar_exact_board_automatic_wfi_outcomes_input_is_before_instruction|
        eassumption|assumption]. }
  exact (scalar_exact_board_replay_actual_schedule_from_reset initial_ram disk sectors
    (scalar_exact_board_before_instruction_admissible_for initial_ram disk sectors
      scalar_exact_board_observed_instruction_or_wfi_trap_admissible) inputs boundaries sf memf
    (scalar_exact_board_before_instruction_matcher_for initial_ram disk sectors
      scalar_exact_board_observed_instruction_or_wfi_trap_admissible
      scalar_exact_board_observed_instruction_or_wfi_trap_matcher)
    (Hlift _ _ _ _ _ _ Hschedule)).
Qed.

End AutomaticWfiOutcomes.
