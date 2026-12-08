(** * Project WFI waiting schedules into the shared labelled source relation *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailPhysicalBus SailScalarPhysicalBus SailBoardInputs MacroSchedule
  SeqMacroOutcome ScheduledOutcomeUniqueness DirectRelaxedBoard
  ScalarAccessBoardExactPmaBoundary ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessSourceBoardMacro ScalarAccessBoardExactPmaSourceLabelledProjection
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiWaitingReplay
  ScalarAccessExactBoardWfiWaitingLabelledReplay.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_wfi_waiting_schedule_projects_labels `{FloatOps}
    sys h inputs labels sysf hf :
  scalar_exact_board_source_waiting_schedule 0x80000000 sys h inputs labels sysf hf ->
  scalar_exact_board_source_labelled_schedule sys h
    (map (fun outcome => (mkHartMacroObservation outcome [], [])) labels) sysf hf.
Proof.
  induction 1 as [sys h | sys h step_no outcome next h' inputs labels sysf hf
    Hwait Hsource Hendpoint Hsteps Htail IH].
  - constructor.
  - change (scalar_exact_board_source_labelled_schedule sys h
      ((mkHartMacroObservation outcome [], []) ::
        map (fun result => (mkHartMacroObservation result [], [])) labels) sysf hf).
    refine (ScalarSourceLabelledNext sys h (mkHartMacroObservation outcome [])
      next h' _ sysf hf _ IH).
    split; [left|exact Hsteps].
    assert (Hmemory : sys_ram next = sys_ram sys) by now rewrite Hendpoint.
    now rewrite Hmemory.
Qed.

Theorem scalar_exact_board_wfi_waiting_replay_projects_labels `{FloatOps}
    sys h s inputs rounds sf memf :
  let board := sail_rva20s64_board_config 0x80000000 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  sail_macro_schedule handle scalar_exact_board_wfi_waiting_admissible
    s mem inputs rounds sf memf ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  scalar_pmp_slot16_not_tor_locked s ->
  exists canonical labels sysf hf,
    sail_schedule_outcomes handle s mem inputs rounds labels /\
    scalar_exact_board_source_labelled_schedule sys h
      (map (fun outcome => (mkHartMacroObservation outcome [], [])) labels) sysf hf /\
    map input_step_no canonical = map input_step_no inputs /\
    map input_mtime canonical = map input_mtime inputs /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys sysf /\
    R_scalar_exact_board_boundary 0x80000000 sysf hf sf /\
    scalar_pmp_slot16_not_tor_locked sf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds /\
    memf = mem.
Proof.
  intros board handle mem Hschedule Hboundary Hslot.
  destruct (realize_exact_board_wfi_waiting_labelled_schedule
    0x80000000 s mem inputs rounds sf memf Hschedule sys h eq_refl Hboundary Hslot)
    as (canonical & labels & sysf & hf & Hnumbers & Htimes & Hsource & Hsail
      & _ & Hpath & Hfinal & Hfinal_slot & Hsafe & Hmem).
  exists canonical, labels, sysf, hf.
  split; [exact Hsail|].
  split; [exact (scalar_exact_board_wfi_waiting_schedule_projects_labels _ _ _ _ _ _ Hsource)|].
  exact (conj Hnumbers (conj Htimes (conj Hpath
    (conj Hfinal (conj Hfinal_slot (conj Hsafe Hmem)))))).
Qed.
