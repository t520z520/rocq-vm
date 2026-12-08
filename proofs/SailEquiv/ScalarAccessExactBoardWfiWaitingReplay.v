(** * Replay supplied Sail idle-or-wake schedules with the slot 16 guard *)
From Stdlib Require Import ZArith.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  HartStateEquiv ScalarAccessBoardRelatedReplay ScalarAccessBoardExactPmaBoundary
  ScalarAccessPmpSlot16 ScalarAccessExactBoardWfiWaitingRound.

Definition scalar_exact_board_wfi_waiting_admissible
    i (s : ST.regstate) (_ : SailPhysicalMemory) : Prop :=
  input_exit_wait i = false /\ macro_clock_inputs_agree i s /\
  exists info, sail_hart_state s = ST.HART_WAITING (ST.WAIT_WFI, info).

Theorem realize_exact_board_wfi_waiting_schedule `{FloatOps}
    ram_size s mem inputs boundaries sf memf :
  let board := sail_rva20s64_board_config ram_size in
  let related sys h state :=
    R_scalar_exact_board_boundary ram_size sys h state /\
    scalar_pmp_slot16_not_tor_locked state in
  sail_macro_schedule (sail_scalar_physical_effects board)
    scalar_exact_board_wfi_waiting_admissible s mem inputs boundaries sf memf ->
  forall sys h,
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    related sys h s ->
    exists sysf hf,
      scalar_board_related_sail_replay board related sys h s inputs boundaries sysf hf /\
      related sysf hf sf /\ memf = mkSailPhysicalMemory (sys_rom sysf) (sys_ram sysf).
Proof.
  intros board related.
  apply (realize_covered_sail_board_schedule_related board related
    scalar_exact_board_wfi_waiting_admissible).
  intros i sys h state waiting final final_mem trace [Hboundary Hslot]
    (Hexit & [Htick _] & info & Hwaiting) _.
  assert (Hwait : hart_wait h = true).
  { pose proof (R_hart_wait _ _ (scalar_exact_boundary_hart _ _ _ _ Hboundary)) as Hwait_rel.
    apply (proj2 (proj1 Hwait_rel)). exists ST.WAIT_WFI, info. exact Hwaiting. }
  destruct (scalar_exact_board_wfi_waiting_round_preserves_slot16
    ram_size sys h state (input_step_no i) Hboundary Hwait Hslot)
    as (sys' & h' & s' & tr & Hrun & _ & _ & Hsteps & Hrelated & _ & Hmemory & _ & _ & Hslot').
  split; [exact Hexit|]. split; [exact Htick|].
  eexists sys', h', s', _, tr.
  split; [exact Hsteps|]. split.
  - unfold ScalarAccessBoardRelatedReplay.board_memory.
    rewrite Hmemory. exact Hrun.
  - exact (conj Hrelated Hslot').
Qed.
