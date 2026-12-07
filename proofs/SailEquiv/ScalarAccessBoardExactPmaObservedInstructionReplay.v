(** * Compose observed RAM, timer LOAD and WFI entry instructions with the automatic board prefix *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailMacroOutcome SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule DirectRelaxedBoard
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardRelatedReplay
  ScalarAccessBoardMachinePmmFramedChain ScalarAccessBoardExactPmaMixedRawDataTrapReplay
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRawRamOutcomeSchedule
  ScalarAccessBoardExactPmaObservedRawRamOutcomeReplay ScalarAccessBoardExactPmaOrdinaryStoreTrapAdmissions
  ScalarAccessBoardExactPmaMixedPendingInterruptReplay ScalarAccessBoardExactPmaMixedObservedInterruptReplay
  ScalarAccessBoardExactPmaObservedWfiEntry ScalarAccessBoardExactPmaObservedTimerLoad
  ScalarAccessBoardExactPmaBeforeInstructionReplay WfiEquiv_ActiveBody.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section ExactObservedInstructionReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Definition scalar_exact_board_observed_instruction_admissible i s mem : Prop :=
  scalar_exact_board_mixed_observed_interrupt_admissible initial_ram disk sectors i s mem \/
  (scalar_exact_board_observed_raw_ram_outcome_admissible initial_ram disk sectors i s mem \/
   scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem) \/
  scalar_exact_board_observed_wfi_entry_input i s mem \/
  scalar_exact_board_observed_timer_load_input initial_ram disk sectors i s mem.

Theorem scalar_exact_board_observed_instruction_matcher :
  scalar_exact_board_actual_macro_matcher initial_ram disk sectors
    scalar_exact_board_observed_instruction_admissible.
Proof.
  intros i sys h s waiting final final_mem trace Hboundary
    [Hprior | [Hram | [Hentry | Htimer]]] Hrun.
  - exact (scalar_exact_board_mixed_observed_interrupt_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hboundary Hprior Hrun).
  - destruct Hboundary as (Hinvariant & Hpmm).
    assert (Hadmit : scalar_exact_board_observed_raw_ram_outcome_admissible
      initial_ram disk sectors i s (board_memory sys)).
    { destruct Hram as [Hexact | Hframed]; [exact Hexact|].
      left. now apply scalar_exact_board_computed_ram_outcome_admits_framed. }
    destruct (scalar_exact_board_observed_raw_ram_outcome_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hadmit Hrun)
      as (sys' & h' & observation & Hmem & [_ _ [[Hsteps _ _] _] Hnext Hcontrols]).
    exists sys', h'. split; [exact Hsteps|]. split; [|exact Hmem].
    exact (conj Hnext (scalar_board_machine_pmm_disabled_of_controls s final Hcontrols Hpmm)).
  - exact (scalar_exact_board_observed_wfi_entry_input_round initial_ram disk sectors i sys h s
      waiting final final_mem trace Hboundary Hentry Hrun).
  - exact (scalar_exact_board_observed_timer_load_input_matcher initial_ram disk sectors i sys h s
      waiting final final_mem trace Hboundary Htimer Hrun).
Qed.

Definition scalar_exact_board_observed_instruction_schedule_input :=
  scalar_exact_board_before_instruction_admissible_for initial_ram disk sectors
    scalar_exact_board_observed_instruction_admissible.

Theorem scalar_exact_board_replay_observed_instruction_schedule_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_observed_instruction_schedule_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_board_related_sail_replay board boundary sys0 h0 s0 inputs boundaries sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  exact (scalar_exact_board_replay_actual_schedule_from_reset initial_ram disk sectors
    scalar_exact_board_observed_instruction_schedule_input inputs boundaries sf memf
    (scalar_exact_board_before_instruction_matcher_for initial_ram disk sectors
      scalar_exact_board_observed_instruction_admissible scalar_exact_board_observed_instruction_matcher)
    Hschedule).
Qed.

Local Definition scalar_observation_enters_wfi (execution : ST.ExecutionResult) info : bool :=
  match execution with
  | ST.Enter_Wait ST.WAIT_WFI => bool_decide (ST.instr_info_instbits info = wfi_base_word)
  | _ => false
  end.

Local Lemma scalar_observation_enters_wfi_sound execution info :
  scalar_observation_enters_wfi execution info = true ->
  execution = ST.Enter_Wait ST.WAIT_WFI /\ ST.instr_info_instbits info = wfi_base_word.
Proof.
  destruct execution as [| |reason| | | | | | | |]; try discriminate.
  destruct reason; try discriminate.
  intro Hbits. split; [reflexivity|]. now apply bool_decide_eq_true in Hbits.
Qed.

Definition scalar_exact_board_automatic_wfi_schedule_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace execution info,
    mem = board_memory sys ->
    boundary sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    sail_macro_observation handle (input_step_no i) false (ST.HART_ACTIVE tt) s mem waiting trace
      (observe_sail_macro_outcome (ST.HART_ACTIVE tt) false waiting (ST.Step_Execute (execution, info))) ->
    scalar_observation_enters_wfi execution info = false ->
    scalar_exact_board_observed_instruction_admissible i s mem.

Theorem scalar_exact_board_automatic_wfi_input_is_observed_instruction i s mem :
  scalar_exact_board_automatic_wfi_schedule_input i s mem ->
  scalar_exact_board_observed_instruction_schedule_input i s mem.
Proof.
  intros (Hexit & Htick & Hadmit).
  split; [exact Hexit|]. split; [intros waiting; now rewrite Htick|].
  intros sys h waiting final final_mem trace execution info Hmem Hboundary Hrun Htyped.
  destruct (scalar_observation_enters_wfi execution info) eqn:Hentry;
    [|exact (Hadmit sys h waiting final final_mem trace execution info Hmem Hboundary Hrun Htyped Hentry)].
  destruct (scalar_observation_enters_wfi_sound _ _ Hentry) as (-> & Hbits).
  pose proof (proj1 Htyped) as Hactive.
  right. right. left.
  split; [exact Hexit|]. split; [exact Htick|].
  intros other_wait other_final other_mem other_trace Hother.
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hother)
    as (Hwaiting & Hend & Hfinal_mem & Htrace).
  subst other_wait other_final other_mem other_trace.
  exists info. split; [|exact Hbits].
  change (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt) in Hactive.
  now rewrite Hexit, Hactive.
Qed.

Theorem scalar_exact_board_replay_automatic_wfi_schedule_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_automatic_wfi_schedule_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf,
    scalar_board_related_sail_replay board boundary sys0 h0 s0 inputs boundaries sysf hf /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  assert (Hlift : forall s mem schedule_inputs schedule_boundaries final final_mem,
    sail_macro_schedule handle scalar_exact_board_automatic_wfi_schedule_input
      s mem schedule_inputs schedule_boundaries final final_mem ->
    sail_macro_schedule handle scalar_exact_board_observed_instruction_schedule_input
      s mem schedule_inputs schedule_boundaries final final_mem).
  { induction 1.
    - constructor.
    - econstructor; [now apply scalar_exact_board_automatic_wfi_input_is_observed_instruction|
        eassumption|assumption]. }
  apply scalar_exact_board_replay_observed_instruction_schedule_from_reset.
  now apply Hlift.
Qed.

End ExactObservedInstructionReplay.
