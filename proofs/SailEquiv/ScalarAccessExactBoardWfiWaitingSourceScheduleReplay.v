(** * Replay a supplied exact source WFI schedule on the generated board *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs MacroSchedule
  SeqMacroOutcome ScheduledOutcomeUniqueness ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaBoundary ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessExactBoardWfiWaitingSource ScalarAccessExactBoardWfiWaitingSchedule
  ScalarAccessExactBoardWfiWaitingReplay.

Import ListNotations.

Theorem replay_exact_board_source_wfi_waiting_admissible_schedule `{FloatOps}
    ram_size sys h inputs labels sysf hf :
  let board := sail_rva20s64_board_config ram_size in
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf ->
  forall s,
    R_scalar_exact_board_boundary ram_size sys h s ->
    scalar_pmp_slot16_not_tor_locked s ->
    exists rounds sf,
      sail_schedule_outcomes (sail_scalar_physical_effects board)
        s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) inputs rounds labels /\
      sail_macro_schedule (sail_scalar_physical_effects board)
        scalar_exact_board_wfi_waiting_admissible
        s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) inputs rounds
        sf (mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf)) /\
      R_scalar_exact_board_boundary ram_size sysf hf sf /\
      scalar_pmp_slot16_not_tor_locked sf /\
      Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds.
Proof.
  intros board Hschedule.
  induction Hschedule as [sys h | sys h step_no outcome next h' inputs labels sysf hf
    Hwait Hsource Hendpoint Hsteps Htail IH]; intros s Hboundary Hslot.
  - exists [], s. split; [constructor|]. split; [constructor|].
    split; [exact Hboundary|]. split; [exact Hslot|constructor].
  - destruct (scalar_exact_board_wfi_waiting_round_matches_source
      ram_size sys h s step_no (mkHartMacroObservation outcome []) h' (sys_ram sys)
      Hboundary Hwait Hslot Hsource)
      as (s' & trace & Hrun & Hlabel & _ & Hboundary' & _ & Hsafe & Hslot').
    rewrite <- Hendpoint in Hboundary'.
    destruct (IH s' Hboundary' Hslot') as (rounds & sf & Hsuffix & Hadmissible_suffix & Hfinal & Hfinal_slot & Hsafety).
    assert (Hmemory : mkSailPhysicalMemory (sys_rom next) (sys_ram next) =
        mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)).
    { now rewrite Hendpoint. }
    rewrite Hmemory in Hsuffix, Hadmissible_suffix.
    assert (Hadmissible : scalar_exact_board_wfi_waiting_admissible
      (sail_board_macro_input ram_size sys step_no false) s
      (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))).
    { split; [reflexivity|]. split.
      - exact (sail_board_samples_current_time ram_size sys step_no false s
          (scalar_exact_boundary_devices _ _ _ _ Hboundary)).
      - destruct (scalar_exact_boundary_wait _ _ _ _ Hboundary Hwait)
          as (info & Hwaiting & _). now exists info. }
    exists ((hart_wait h', s', mkSailPhysicalMemory (sys_rom sys) (sys_ram sys), trace) :: rounds), sf.
    split; [econstructor; [exact Hrun|exact Hlabel|exact Hsuffix]|].
    split; [econstructor; [exact Hadmissible|exact Hrun|exact Hadmissible_suffix]|].
    split; [exact Hfinal|]. split; [exact Hfinal_slot|now constructor].
Qed.

Theorem replay_exact_board_source_wfi_waiting_schedule `{FloatOps}
    ram_size sys h inputs labels sysf hf :
  let board := sail_rva20s64_board_config ram_size in
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf ->
  forall s,
    R_scalar_exact_board_boundary ram_size sys h s ->
    scalar_pmp_slot16_not_tor_locked s ->
    exists rounds sf,
      sail_schedule_outcomes (sail_scalar_physical_effects board)
        s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) inputs rounds labels /\
      R_scalar_exact_board_boundary ram_size sysf hf sf /\
      scalar_pmp_slot16_not_tor_locked sf /\
      Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds.
Proof.
  intros board Hschedule s Hboundary Hslot.
  destruct (replay_exact_board_source_wfi_waiting_admissible_schedule
    ram_size sys h inputs labels sysf hf Hschedule s Hboundary Hslot)
    as (rounds & sf & Houtcomes & _ & Hfinal & Hguard & Htraces).
  exists rounds, sf.
  exact (conj Houtcomes (conj Hfinal (conj Hguard Htraces))).
Qed.
