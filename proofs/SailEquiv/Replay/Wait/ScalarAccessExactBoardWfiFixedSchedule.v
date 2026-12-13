(** * Relate a supplied source WFI schedule to a fixed generated run *)
From Stdlib Require Import List.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus SailScalarPhysicalBus
  MacroSchedule ScheduledOutcomeUniqueness SailScheduleDeterminism
  ScalarAccessBoardExactPmaBoundary ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace
  ScalarAccessExactBoardWfiWaitingSchedule ScalarAccessExactBoardWfiWaitingReplay
  ScalarAccessExactBoardWfiWaitingSourceScheduleReplay.

Theorem replay_exact_board_source_wfi_waiting_on_fixed_run `{FloatOps}
    ram_size sys h inputs labels sysf hf s rounds sf mf admitted :
  let board := sail_rva20s64_board_config ram_size in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  scalar_exact_board_source_waiting_schedule ram_size sys h inputs labels sysf hf ->
  R_scalar_exact_board_boundary ram_size sys h s ->
  scalar_pmp_slot16_not_tor_locked s ->
  sail_macro_schedule handle admitted s mem inputs rounds sf mf ->
  sail_schedule_outcomes handle s mem inputs rounds labels /\
  R_scalar_exact_board_boundary ram_size sysf hf sf /\
  mf = mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf) /\
  scalar_pmp_slot16_not_tor_locked sf /\
  Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) rounds.
Proof.
  intros board handle mem Hsource Hboundary Hslot Hfixed.
  destruct (replay_exact_board_source_wfi_waiting_admissible_schedule
    ram_size sys h inputs labels sysf hf Hsource s Hboundary Hslot)
    as (replay & replay_state & Hlabels & Hreplay & Hfinal & Hfinal_slot & Hsafe).
  destruct (sail_macro_schedule_deterministic handle scalar_exact_board_wfi_waiting_admissible admitted
    s mem inputs replay replay_state (mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf))
    rounds sf mf Hreplay Hfixed) as (Hrounds & Hstate & Hmemory).
  subst rounds sf mf. exact (conj Hlabels (conj Hfinal (conj eq_refl (conj Hfinal_slot Hsafe)))).
Qed.
