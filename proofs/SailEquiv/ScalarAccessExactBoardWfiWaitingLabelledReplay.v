(** * Exact source labels for a supplied finite generated WFI schedule *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailRunDeterminism
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs MacroSchedule
  SeqMacroOutcome BoundaryOutcomeAgreement ScheduledOutcomeUniqueness
  ScalarAccessBoardReplay DirectRelaxedBoard HartStateEquiv ScalarAccessBoardExactPmaBoundary
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessExactBoardWfiWaitingRound ScalarAccessExactBoardWfiWaitingSchedule
  ScalarAccessExactBoardWfiWaitingReplay.

Import ListNotations.

Theorem realize_exact_board_wfi_waiting_labelled_schedule `{FloatOps}
    ram_size s mem inputs rounds sf memf :
  let board := sail_rva20s64_board_config ram_size in
  let handle := sail_scalar_physical_effects board in
  sail_macro_schedule handle scalar_exact_board_wfi_waiting_admissible
    s mem inputs rounds sf memf ->
  forall sys h,
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    R_scalar_exact_board_boundary ram_size sys h s ->
    scalar_pmp_slot16_not_tor_locked s ->
    exists canonical labels sysf hf,
      map input_step_no canonical = map input_step_no inputs /\
      map input_mtime canonical = map input_mtime inputs /\
      scalar_exact_board_source_waiting_schedule ram_size sys h canonical labels sysf hf /\
      sail_schedule_outcomes handle s mem inputs rounds labels /\
      clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sysf /\
      clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf /\
      R_scalar_exact_board_boundary ram_size sysf hf sf /\
      scalar_pmp_slot16_not_tor_locked sf /\
      Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
      memf = mem.
Proof.
  intros board handle Hschedule.
  induction Hschedule as [s mem | s mem i waiting s1 mem1 trace inputs rounds sf memf
    Hadmissible Hrun Htail IH]; intros sys h Hmem Hrelated Hslot.
  - exists [], [], sys, h.
    split; [reflexivity|]. split; [reflexivity|]. split; [constructor|]. split; [constructor|].
    split; [apply rt_refl|]. split; [apply rt_refl|]. split; [exact Hrelated|].
    split; [exact Hslot|]. split; [constructor|reflexivity].
  - subst mem.
    destruct Hadmissible as (Hexit & [Htick Htime] & info & Hwaiting).
    pose proof (proj2 (sail_board_samples_current_time ram_size sys (input_step_no i) false s
      (scalar_exact_boundary_devices _ _ _ _ Hrelated))) as Hcanonical_time.
    assert (Hwait : hart_wait h = true).
    { pose proof (R_hart_wait _ _ (scalar_exact_boundary_hart _ _ _ _ Hrelated)) as Hwait_rel.
      apply (proj2 (proj1 Hwait_rel)). exists ST.WAIT_WFI, info. exact Hwaiting. }
    destruct (scalar_exact_board_wfi_waiting_round_preserves_slot16
      ram_size sys h s (input_step_no i) Hrelated Hwait Hslot)
      as (sys1 & h1 & matched & matched_trace & Hcanonical & Hlabel & Hsource
        & Hsteps & Hrel1 & Hendpoint & Hmemory & _ & Hsafe & Hslot1).
    pose proof (ScalarAccessBoardReplay.scalar_board_run_with_clock_policy board
      (input_step_no i) false (input_tick i) _ _ _ _ _ _ Htick Hcanonical) as Hmatching.
    rewrite <- Hexit in Hmatching.
    destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Hrun Hmatching) as (Hwaiting_result & Hstate & Hphysical & Htrace).
    subst waiting s1 mem1 trace.
    destruct (IH sys1 h1 (eq_sym Hmemory) Hrel1 Hslot1)
      as (canonical & labels & sysf & hf & Hnumbers & Htimes & Hmatched & Hlabels
        & Hsuffix & _ & Hfinal & Hfinal_slot & Hsafe_suffix & Hmemf).
    lazymatch type of Hlabel with
    | sail_macro_observes_hart_outcome _ _ _ _ _ _ _ ?outcome =>
        exists (sail_board_macro_input ram_size sys (input_step_no i) false :: canonical),
          (outcome :: labels), sysf, hf
    end.
    split; [simpl; now rewrite Hnumbers|].
    split.
    { change (input_mtime (sail_board_macro_input ram_size sys (input_step_no i) false) ::
        map input_mtime canonical = input_mtime i :: map input_mtime inputs).
      now rewrite Hcanonical_time, Htime, Htimes. }
    split; [econstructor; [exact Hwait|exact Hsource|exact Hendpoint|exact Hsteps|exact Hmatched]|].
    split.
    { econstructor; [exact Hrun|now rewrite Hexit|exact Hlabels]. }
    assert (Hsource_path : clos_refl_trans SysState
      (fun before after => sys_step board before EvSilent after) sys sysf).
    { eapply rt_trans; eassumption. }
    split; [exact Hsource_path|].
    split; [apply sail_board_silent_schedule_in_relaxed_board; [reflexivity|exact Hsource_path]|].
    split; [exact Hfinal|]. split; [exact Hfinal_slot|].
    split; [now constructor|exact Hmemf].
Qed.
